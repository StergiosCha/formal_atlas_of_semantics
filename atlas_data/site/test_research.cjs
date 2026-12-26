// Exercise the real generated router and the independently bundled research.
const fs=require('fs'), path=require('path'), vm=require('vm');
const assert=require('assert/strict'), crypto=require('crypto');
const root=path.resolve(__dirname,'../..');
const html=fs.readFileSync(path.join(__dirname,'index.html'),'utf8');
const blocks=[...html.matchAll(/<script\b([^>]*)>([\s\S]*?)<\/script>/gi)];
const data=JSON.parse(blocks.find(m=>/application\/json/.test(m[1]))[2]);
const script=new vm.Script(blocks.filter(m=>!/application\/json/.test(m[1])&&m[2].trim())[0][2]);
const app={innerHTML:''};
const context=vm.createContext({document:{getElementById:()=>({textContent:JSON.stringify(data)}),
  querySelector:()=>app,querySelectorAll:()=>[]},location:{hash:'#/'},
  window:{scrollTo(){}},addEventListener(){}});
const run=s=>vm.runInContext(s,context);
script.runInContext(context,{timeout:5000});
assert(html.includes('href="#/research" data-r="research"'));
assert(app.innerHTML.includes('Montague’s PTQ'));
const before=run('JSON.stringify([D.files,D.papers,D.edges,D.stats,D.workspace_library_sha256])');
run("location.hash='#/research';route()");
assert(app.innerHTML.includes('Montague’s PTQ'));
assert(app.innerHTML.includes('Independent semantic review pending'));
assert(app.innerHTML.includes('Whole-search completeness is unproved'));
assert(app.innerHTML.includes('Use the package build instructions'));
assert(!app.innerHTML.includes('href="#/edit/research__'));
assert(app.innerHTML.includes('href="#/research/gallin"'));
const comparisonPage='research/ttr-mtt-montague/index.html';
assert(app.innerHTML.includes(`href="${comparisonPage}#books"`));
assert(run('vComparison()').includes(`href="${comparisonPage}#books"`));
const study=fs.readFileSync(path.join(__dirname,comparisonPage),'utf8');
for(const id of ['books','five-farmers','attitudes','modification','verification','sources']){
  assert(study.includes(`id="${id}"`),id);
}
const greekRoute='#/research/greek-double-ke';
assert(app.innerHTML.includes(`href="${greekRoute}"`));
const greek=run('vGreekDoubleKe()');
const greekSource=fs.readFileSync(path.join(root,data.greek_double_ke.path),'utf8');
assert.equal(data.reader_files[data.greek_double_ke.path].text,greekSource);
assert(greek.includes('Stergios Chatzikyriakidis and Giorgos Spathas'));
assert(greek.includes('Herodotus 1.11.2'));
assert(run('vSources()').includes(`href="${greekRoute}"`));
for(const key of ['extras__additive','extras__additive_new']){
  assert(run(`vTheory('${key}')`).includes(`href="${greekRoute}"`));
  assert(run(`vProof('${key}')`).includes(`href="${greekRoute}"`));
}
const results=[...greek.matchAll(/DoubleAdditive\.v\?line=(\d+)"><code>(\w+)<\/code>/g)];
assert.equal(results.length,7);
for(const [,line,name] of results){
  assert(greekSource.split('\n')[Number(line)-1].includes(name),name);
}
const leanResults=[...greek.matchAll(/aria-label="Lean proof of (\w+)" href="([^"]+\.lean\?line=(\d+))"/g)];
assert.equal(leanResults.length,results.length);
for(const [,name,href,line] of leanResults){
  run('location.hash='+JSON.stringify(href)+';route()');
  assert(app.innerHTML.includes('<h2>'+name+'</h2>'),name);
  assert(app.innerHTML.includes('id="coq-L'+line+'" class="proof-line selected"'),name);
  assert(app.innerHTML.includes('Download .lean'),name);
}
run("location.hash='#/research';route()");
const montague=app.innerHTML;
run(`location.hash='${greekRoute}';route()`);
assert.equal(app.innerHTML,greek);
run("location.hash='#/research/gallin';route()");
const gallin=app.innerHTML;
assert(gallin.includes('Gallin’s models and proof translation'));
assert(gallin.includes('not reverse proof equivalence'));
assert(gallin.includes('R1-R8'));
assert(gallin.includes('Use the package build instructions'));
assert(!gallin.includes('href="#/edit/'));
assert.equal(Object.keys(data.research.sources).length,79);
assert.equal(data.research.packages.length,4);
for(const [key,source] of Object.entries(data.research.sources)){
  assert(!data.proof_sources[key]);
  const isGallin=source.research.package==='montague_gallin';
  assert((isGallin?gallin:montague).includes(`href="#/research-proof/${key}"`),key);
  assert(!(isGallin?montague:gallin).includes(`href="#/research-proof/${key}"`),key);
  assert.equal(source.text,fs.readFileSync(path.join(root,source.path),'utf8'));
  assert.equal(source.sha256,crypto.createHash('sha256').update(source.text).digest('hex'));
}
for(const feature of [...data.research.features,...data.research.gallin_features]){
  run(`location.hash=${JSON.stringify(`#/research-proof/${feature.key}?line=${feature.line}`)};route()`);
  assert(app.innerHTML.includes(feature.name));
  assert(app.innerHTML.includes(`id="coq-L${feature.line}" class="proof-line selected"`));
  assert(app.innerHTML.includes('Proof.'));
  assert(app.innerHTML.includes('Download .v'));
  assert(app.innerHTML.includes('no global axiom dependencies for this '+(feature.kind==='definition'?'declaration':'theorem')));
  assert(app.innerHTML.includes('Explicit model and theorem premises still apply'));
  assert(!app.innerHTML.includes('Edit and run in Rocq'));
  assert(!app.innerHTML.includes('href="#/theory/research__'));
  if(feature.key.startsWith('research__montague_gallin__')){
    assert(app.innerHTML.includes('href="#/research/gallin">Back to research'));
    if(feature.kind==='definition')assert(app.innerHTML.includes('Defined.'));
  }
}
const legacyKey='research__montague_legacy__LegacyTranslation';
const legacy=data.research.sources[legacyKey];
const decl=legacy.declarations.find(d=>d.name==='legacy_open_preservation');
assert(run(`vProof('${legacyKey}',${decl.line})`).includes('LegacyPTQ.PTQ_deep2'));
run("D.revision='"+'a'.repeat(40)+"'");
assert(run('vResearch()').includes(`/blob/${'a'.repeat(40)}/deep/montague_ptq/SOURCE_MAP.md`));
assert(run('vGallinResearch()').includes(`/blob/${'a'.repeat(40)}/deep/montague_gallin/FULL_PROOF_TRANSLATION.md`));
for(const route of ['#/research/missing','#/research/gallin/missing']){
  run(`location.hash=${JSON.stringify(route)};route()`);
  assert(!app.innerHTML.includes('research-page'));
}
for(const key of ['missing','__proto__','constructor']){
  run(`location.hash='#/research-proof/${key}';route()`);
  assert(!app.innerHTML.includes('reader-codebar'));
}
const key=data.research.features[0].key;
run(`D.research.sources['${key}'].text='<img src=x onerror=alert(1)>'`);
const escaped=run(`vProof('${key}',1)`);
assert(escaped.includes('&lt;img src=x'));
assert(!escaped.includes('<img src=x'));
let blob,download;
context.Blob=class{constructor(parts){blob=parts.join('');}};
context.URL={createObjectURL(){return 'blob:test'},revokeObjectURL(){}};
context.setTimeout=fn=>fn();
context.document.createElement=()=>({click(){download=this.download},remove(){}});
context.document.body={appendChild(){}};
run(`location.hash='#/research-proof/${key}?line=1';downloadProof()`);
assert.equal(blob,'<img src=x onerror=alert(1)>');
assert.equal(download,'Meaning.v');
assert.equal(run('JSON.stringify([D.files,D.papers,D.edges,D.stats,D.workspace_library_sha256])'),before);
console.log('Separate Montague/Gallin routes, 79 source hashes, proof/definition audits, downloads and atlas/live-library isolation checked.');

for (const extension of data.extension_studies.filter(study => study.results)) {
  const page = run('vExtensions(' + JSON.stringify(extension.id) + ')');
  for (const foundation of extension.foundations || []) {
    assert(page.includes('href="#/file/' + encodeURIComponent(foundation.path) + '"'));
    assert(run('proofKeyByPath.has(' + JSON.stringify(foundation.path) + ')'));
  }
  for (const result of extension.results) {
    const source = data.reader_files[result.file];
    if (extension.verification) {
      assert.equal(source.verification_log, 'research/extensions/' + extension.verification);
      const log = fs.readFileSync(path.join(root, source.verification_log), 'utf8');
      assert(log.includes(source.sha256));
      // DPL loads two global principles. Check each kernel summary separately,
      // including both the independent DMG proofs and their DPL bridge.
      const dpl = ['Coq.Logic.Classical_Prop.classic',
                   'Coq.Logic.FunctionalExtensionality.functional_extensionality_dep'];
      if (['common-recipients','anaphora-purchases','dynamic-montague-grammar','muskens-cdrt'].includes(extension.id)) {
        const summaries = [...log.matchAll(/^\* Axioms:([^*]+)\* Constants\/Inductives/gm)]
          .map(m=>m[1].trim().split(/\s+/).sort());
        if (extension.id === 'muskens-cdrt') {
          assert.deepEqual(summaries, [['<none>'], dpl, dpl]);
        } else if (extension.id === 'dynamic-montague-grammar') {
          assert.deepEqual(summaries, [['<none>'], dpl]);
        } else {
          assert.deepEqual(summaries, [dpl]);
          assert(!/^Axioms:/m.test(log));
          assert(log.includes('Closed under the global context'));
        }
      } else {
        assert(log.includes('* Axioms: <none>'));
      }
    }
    const line = source.text.split('\n')[result.line - 1];
    assert(line.includes(result.name.split('.').pop()), result.name);
    assert(page.includes('href="#/file/' + encodeURIComponent(result.file) + '?line=' + result.line + '"'));
  }
  const note = 'research/extensions/' + extension.notes;
  assert(fs.existsSync(path.join(root, note)));
  for (const citation of extension.works) {
    assert(data.paper_index.some(work => (work.citation === citation || work.aliases.includes(citation))
      && work.links.some(link => link.href === '#/extensions/' + extension.id)), citation);
  }
}

const measurement = data.extension_studies.find(s => s.id === 'spathas-alexiadou');
const measurementPage = run('vExtensions("spathas-alexiadou")');
assert(measurementPage.includes('href="https://doi.org/10.16995/glossa.5862"'));
assert(measurementPage.includes('What must be equal in example (191)?'));
assert.deepEqual(measurement.report.flatMap(s => s.evidence).sort(),
  measurement.results.map(r => r.name).sort());
assert.equal(measurement.results.length, 25);

const sums = data.extension_studies.find(s=>s.id==='mereology-vectors');
const sumsRoute = '#/extensions/'+sums.id;
const navigate = hash=>{run('location.hash='+JSON.stringify(hash)+';route()');return app.innerHTML};
const sumsPage = navigate(sumsRoute);
assert(sumsPage.includes('href="'+sums.activity.href+'"'));
assert(run('vTutorials()').includes(sums.activity.href));
assert(run('vResearch()').includes(sumsRoute));
assert.deepEqual(sums.report.flatMap(s=>s.evidence).sort(),sums.results.map(r=>r.name).sort());
const exercise = fs.readFileSync(path.join(__dirname,sums.activity.href),'utf8');
assert(exercise.includes('../../index.html'+sumsRoute));
const directLinks = [...exercise.matchAll(/href="\.\.\/\.\.\/index\.html(#\/file\/[^"]+)"/g)].map(m=>m[1]);
assert.equal(directLinks.length,3);
for (const result of sums.results) {
  const hash='#/file/'+encodeURIComponent(result.file)+'?line='+result.line;
  if(['strict_alone_fails','unique_failure','numeral_without_cum'].includes(result.name))assert(directLinks.includes(hash));
  const proof=navigate(hash);
  assert(proof.includes('id="coq-L'+result.line+'" class="proof-line selected"'),result.name);
  assert(proof.includes('Download .v'));
}
console.log('Mereology exercise, catalogue and '+sums.results.length+' proof routes checked.');
