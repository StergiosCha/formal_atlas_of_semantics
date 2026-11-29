// Exercise the built router and evidence rendering. Browser checks are separate.
const fs=require('node:fs');
const vm=require('node:vm');
const assert=require('node:assert/strict');
const html=fs.readFileSync(__dirname+'/index.html','utf8');
const blocks=[...html.matchAll(/<script\b([^>]*)>([\s\S]*?)<\/script>/gi)];
const data=JSON.parse(blocks.find(m=>/application\/json/.test(m[1]))[2]);
const app={innerHTML:''};
const context=vm.createContext({
  document:{getElementById:()=>({textContent:JSON.stringify(data)}),querySelector:()=>app,querySelectorAll:()=>[]},
  location:{hash:'#/'},window:{scrollTo(){}},addEventListener(){},localStorage:{getItem(){return null;}}
});
vm.runInContext(blocks.find(m=>!/application\/json/.test(m[1])&&m[2].trim())[2],context);
const run=s=>vm.runInContext(s,context);
const route=path=>{run(`location.hash=${JSON.stringify('#/'+path)};route()`);return app.innerHTML;};
for(const path of ['explore','experiment','result/witnesses','reading','papers','theories','plate','sources','comparison','edges','exhibits']){
  assert(!route(path).includes('Not on the map.'),path);
}
assert.equal((html.match(/data-r="(?:explore|compare|experiment|about)"/g)||[]).length,4);
assert(route('explore').includes(`${data.papers.length} survey entries`));
for(const file of data.files){
  assert(!run(`shortPath(${JSON.stringify(file.file)})`).startsWith('/'),file.file);
}
for(const entry of [route(''),route('tutorials'),route('experiment')]){
  for(const action of ['Open Rocq editor','Open Lean editor','Open Agda editor','Explain Rocq code with AI'])assert(entry.includes(action),action);
}
assert(route('experiment').includes('No API key needed'));
const key='atlas__witness_contract', result=route('result/witnesses');
for(const name of ['independent_inhabited','shared_empty','no_total_recovery']){
  const declaration=data.proof_sources[key].declarations.find(d=>d.name===`Packages.Separation.${name}`);
  assert(declaration&&declaration.status==='proved');
  assert(result.includes(`#/proof/${key}?line=${declaration.line}`));
}
assert(result.includes('id="witness-answer" class="witness-answer" hidden'));
assert(result.includes('does <strong>not</strong> show that TTR and MTT are equivalent'));
assert(result.includes('not an independent human review'));
assert(!result.includes('sk-or-'));
assert.equal(run("declarationURL('missing','x')"),null);
assert(route('result/unknown').includes('Not on the map.'));
run("D.revision='"+'a'.repeat(40)+"'");
assert(run('vWitnessResult()').includes('/blob/'+'a'.repeat(40)+'/atlas_data/audits/'));
run("D.revision='working copy'");
assert(run('vWitnessResult()').includes('/blob/main/atlas_data/audits/'));

const line=data.proof_sources[key].declarations.find(d=>d.name==='Packages.Separation.shared_empty').line;
const reader=route(`proof/${key}?line=${line}`);
for(const text of ['Find a declaration','Claim in the record','Compilation','Assumptions','Source correspondence','Recorded pass','Closed under the global context','Original audits never transfer'])assert(reader.includes(text),text);
assert(reader.includes(`#/edit/${key}?line=${line}`));
assert(reader.includes('Source SHA256'));
assert(reader.includes('id="proof-fallback"'));
assert(reader.includes('id="proof-editor" hidden'));
assert(reader.includes('aria-current="location"'));
assert(run(`vTheory('${key}')`).includes('#/result/witnesses'));

// Never promote missing audits, failed compiles or unresolved assumption queries.
run(`D.proof_sources['${key}'].audit.compile.ok=false`);
assert(run(`vProof('${key}',${line})`).includes('Recorded failure'));
assert(!run(`vProof('${key}',${line})`).includes('Closed under the global context'));
run(`D.proof_sources['${key}'].audit.compile.ok=true;D.proof_sources['${key}'].audit.assumptions.unresolved=['missing']`);
assert(!run(`vProof('${key}',${line})`).includes('Closed under the global context'));
run(`D.proof_sources['${key}'].audit=null`);
assert(run(`vProof('${key}',${line})`).includes('Not recorded'));
run(`byKey['${key}'].summary='<img src=x onerror=alert(1)>';byKey['${key}'].theorems[10].source_claim='<script>bad()</script>'`);
assert(!run(`vProof('${key}',${line})`).includes('<img src=x'));
assert(!run(`vProof('${key}',${line})`).includes('<script>bad()'));
// Missing proof support must not produce a fabricated guided-result link.
run(`D.proof_sources['${key}'].declarations=[]`);
assert(run('vWitnessResult()').includes('Not on the map.'));
console.log('Discovery routes, exact guided-proof links, provenance, reader audits and fail-closed rendering checked.');

const historyPath='research/proof-assistants/index.html';
assert(route('reading').includes('href="'+historyPath+'"'));
const history=fs.readFileSync(__dirname+'/'+historyPath,'utf8');
assert(history.includes('101167526'));
for(const [,href] of history.matchAll(/href="\.\.\/\.\.\/index\.html#\/(file\/[^"]+)"/g)){
  const suffix=decodeURIComponent(href).split('?')[0].split('.').pop();
  assert(route(href).includes('Download .'+suffix),href);
}

const lessonPath = 'research/three-assistants/index.html';
for (const entry of ['reading', 'research/greek-double-ke']) {
  assert(route(entry).includes('href="' + lessonPath + '"'), entry);
}
const lesson = fs.readFileSync(__dirname + '/' + lessonPath, 'utf8');
const panels = [...lesson.matchAll(/<h3>(Rocq|Lean|Agda)<\/h3><pre tabindex="0"><code>([\s\S]*?)<\/code><\/pre><a href="\.\.\/\.\.\/index\.html#\/(file\/([^?"]+)\?line=(\d+))"/g)];
assert.equal(panels.length, 15);
const entities = {'&lt;': '<', '&gt;': '>', '&quot;': '"', '&#x27;': "'", '&amp;': '&'};
for (const [i, [, language, excerpt, target, encodedPath, first]] of panels.entries()) {
  assert.equal(language, ['Rocq','Lean','Agda'][i % 3]);
  const file = decodeURIComponent(encodedPath);
  const proof = fs.readFileSync(__dirname + '/../../' + file, 'utf8').split('\n');
  const displayed = excerpt.replace(/&(?:lt|gt|quot|#x27|amp);/g, m => entities[m]).split('\n');
  const start = Number(first) - 1;
  const original = proof.slice(start, start + displayed.length);
  const indent = Math.min(...original.filter(x => x.trim()).map(x => x.match(/^ */)[0].length));
  assert.deepEqual(displayed, original.map(x => x.slice(indent)), target);
  assert(route(target).includes('id="coq-L' + first + '" class="proof-line selected"'), target);
}
const model = Object.fromEntries(['john', 'george', 'allowGeorge', 'allowJohn'].map(id => [id, {checked: true}]));
model.observation = {};
let update;
model.model = {addEventListener(event, fn) {assert.equal(event, 'change'); update = fn;}};
vm.runInNewContext(lesson.match(/<script>([\s\S]*?)<\/script>/)[1], {
  document: {getElementById: id => model[id]}
});
for (let state = 0; state < 16; state++) {
  ['john', 'george', 'allowGeorge', 'allowJohn'].forEach((id, i) => { model[id].checked = !!(state & (1 << i)); });
  update();
  const distribution = (state & 3) === 3;
  const result = model.observation.textContent;
  assert(result.startsWith('Distribution: ' + (distribution ? 'true.' : 'false.')));
  assert(result.includes('Double additive defined and true: ' + (state === 15 ? 'yes.' : 'no.')));
  assert.equal(result.includes('John lacks a witness.'), (state & 6) !== 6);
  assert.equal(result.includes('George lacks a witness.'), (state & 9) !== 9);
}
console.log('All fifteen tutorial excerpts, reader lines and sixteen settings of the two-person model checked.');
