// Run the offline illustration without a browser. Check the truth values
// against the explicit proper-part pairs of the seven-element order.
const { readFileSync } = require('node:fs')
const vm = require('node:vm')
const assert = require('node:assert/strict')
const html = readFileSync(__dirname+'/../../../atlas_data/site/research/mereology-vectors/index.html','utf8')
const elements = new Map()
function element(){
  return {dataset:{},children:[],checked:false,
    append(...xs){this.children.push(...xs)},
    get textContent(){return this._text || ''},
    set textContent(value){this.children=[];this._text=value},
    insertRow(){const r=element();this.append(r);return r},
    insertCell(){return this.insertRow()},
    set id(name){elements.set(name,this)}}
}
for(const m of html.matchAll(/\bid="([^"]+)"/g))elements.set(m[1],element())
const el=id=>elements.get(id)
const document={createElement:element,getElementById:el,
  addEventListener(name,callback){this[name]=callback}}
el('extra').checked=true
vm.runInNewContext(html.split('<script>')[1].split('</script>')[0],{document},{timeout:1000})
function gap(){return el('answer').dataset.gap==='yes'}
assert.ok(gap())
el('extra').checked=false
document.change()
assert.ok(!gap())
el('gap').onclick()
assert.ok(gap())
el('num').onclick()
assert.equal(el('answer').textContent,'Noun passes. Event predicate passes.')
assert.equal(el('rows').children[2].children[2].textContent,'ab')
let gaps=0
for(let k=0;k<2;k++)for(let m=0;m<128;m++){
 const enabled=i=>!!(m&(1<<(i-1)))
 el('extra').checked=!!k
 for(let x=1;x<=7;x++)el('t'+x).checked=enabled(x)
 document.change()
 const a=el('answer').textContent
 const fails=[[1,3],[1,5],[1,7],[2,3],[2,6],[2,7],[3,7],[4,5],[4,6],[4,7],[5,7],[6,7]].some(([x,y])=>enabled(x)&&enabled(y))
 const lost=enabled(3)&&(enabled(1)||enabled(2)||(k===1&&enabled(4)))
 assert.equal(a.includes('Noun fails'),fails)
 assert.equal(a.includes('Event predicate fails'),lost)
 assert.equal(gap(),!fails&&lost)
 if(gap())gaps++
}
assert.equal(gaps,1)
console.log('All 256 combinations passed. Exactly one loses quantization.')
