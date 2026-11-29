/* Editor for whole-file checks, including the Lean and Agda tutorials. */
window.AtlasDraft = (() => {
  const names = {v:'Rocq', lean:'Lean', agda:'Agda'};
  function language(source) { return names[source.path.split('.').pop()]; }
  function render(source) {
    const lang = language(source);
    return `<div class="wrap"><section><a class="textlink" href="${fileURL(source.path)}">Published source</a>
      <h1>${esc(source.path.split('/').pop())}</h1><p>Edit your own copy. Your draft stays in this browser. Checking sends this copy to the Atlas ${lang} checker.</p>
      <label for="draft-code">${lang} source</label><textarea id="draft-code" spellcheck="false" autocapitalize="off" aria-label="${lang} source"></textarea>
      <div class="cta"><button class="btn" id="draft-check">Check with ${lang}</button>
      <button class="btn ghost" id="draft-download">Download my copy</button><button class="btn ghost" id="draft-restore">Restore published text</button></div>
      <p id="draft-status" role="status"></p><pre id="draft-output" aria-label="Compiler output"></pre>
      ${lang==='Rocq'?'<p class="small">This checker supplies the standard Atlas library. A research file that imports a separately built package may need the package’s local build instructions.</p>':''}
      <a class="textlink" href="#/tutorials">Tutorials and earlier courses</a></section></div>`;
  }
  function mount(source, requestedLine) {
    const code = document.getElementById('draft-code'), status = document.getElementById('draft-status');
    const output = document.getElementById('draft-output'), check = document.getElementById('draft-check');
    const key = 'atlas-private-draft:' + source.path + ':' + source.sha256;
    let draft=null;
    try {draft=localStorage.getItem(key);} catch (_) {}
    code.value = draft ?? source.text;
    status.textContent = draft===null?'Published text loaded.':'Your browser draft was restored.';
    const offset = code.value.split('\n').slice(0, Math.max(0,(Number(requestedLine)||1)-1)).join('\n').length;
    code.setSelectionRange(offset ? offset+1 : 0,offset ? offset+1 : 0);
    let changed = 0;
    code.oninput = () => {
      changed++;
      output.textContent = '';
      try {localStorage.setItem(key,code.value); status.textContent='Draft saved in this browser.';}
      catch (_) {status.textContent='Browser storage is unavailable. Download your copy to keep it.';}
    };
    check.onclick = async () => {
      const version=changed, lang=language(source);
      check.disabled=true; status.textContent='Checking with '+lang+'…'; output.textContent='';
      try {
        const response = await fetch(AtlasWorkspace.endpoint(AtlasWorkspace.defaultBackend())+'/tutorial/check',
          {method:'POST',credentials:'omit',redirect:'error',headers:{'Content-Type':'application/json'},
           body:JSON.stringify({path:source.path,code:code.value}), signal:AbortSignal.timeout(55000)});
        const result=await response.json();
        if (!response.ok) throw new Error(result?.message || 'The checker returned HTTP '+response.status+'.');
        if(version===changed) {
          status.textContent=lang+(result.ok?' accepted this copy.':' rejected this copy.');
          output.textContent=result.output;
        }
      } catch(error) {
        if(version===changed) status.textContent='Check failed. '+error.message;
      } finally {check.disabled=false;}
    };
    document.getElementById('draft-restore').onclick=()=>{
      if(code.value!==source.text && confirm('Replace your draft with the published text?')) {
        code.value=source.text; code.oninput();
      }
    };
    document.getElementById('draft-download').onclick=()=>{
      const url=URL.createObjectURL(new Blob([code.value],{type:'text/plain;charset=utf-8'}));
      const a=document.createElement('a'); a.href=url; a.download=source.path.split('/').pop(); a.click();
      setTimeout(()=>URL.revokeObjectURL(url),1000);
    };
  }
  return {render,mount};
})();
