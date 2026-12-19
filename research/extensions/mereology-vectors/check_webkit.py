"""Check the local exercise with QtWebKit in an offscreen viewport."""
from PyQt5.QtWebKitWidgets import QWebPage
from PyQt5.QtWidgets import QApplication
from PyQt5.QtCore import QSize
from pathlib import Path
a=QApplication(['atlas','-platform','offscreen'])
errors=[]
class Page(QWebPage):
 def javaScriptConsoleMessage(self,msg,num,src): errors.append((num, msg))
p=Page();f=p.mainFrame();js=f.evaluateJavaScript
print(js('navigator.userAgent'))
for width in [360,1024]:
 p.setViewportSize(QSize(width,800))
 f.setHtml((Path(__file__).resolve().parents[3] / 'atlas_data/site/research/mereology-vectors/index.html').read_text());a.processEvents()
 print(width,js('document.querySelector("#answer").textContent'),js('document.documentElement.scrollWidth'),js('document.querySelectorAll("input").length'))
 assert js('document.getElementById("answer").dataset.gap')=='yes'
 assert js('document.documentElement.scrollWidth')<=width
 for name,gap in [('extra','no'),('gap','yes'),('num','no'),('all','no'),('clear','no')]:
  js('document.getElementById("%s").click()'%name)
  assert js('document.getElementById("answer").dataset.gap')==gap,name
 r=js("""(function(){
 var out=[],get=function(id){return document.getElementById(id)}
 for(var k=0;k<2;k++)for(var m=0;m<128;m++){
 get('extra').checked=!!k
 for(var i=1;i<=7;i++)get('t'+i).checked=!!(m&(1<<(i-1)))
 get('extra').dispatchEvent(new Event('change',{bubbles:true}))
 out.push([get('answer').textContent,get('answer').dataset.gap])}
 return out})()""")
 assert len(r)==256
 for i,(s,g) in enumerate(r):
  k,m=divmod(i,128)
  on=lambda n: bool(m&(1<<(n-1)))
  bad=any(on(x) and on(y) for x,y in [(1,3),(1,5),(1,7),(2,3),(2,6),(2,7),(3,7),(4,5),(4,6),(4,7),(5,7),(6,7)])
  lost=on(3) and (on(1) or on(2) or (k==1 and on(4)))
  assert ('Noun fails' in s)==bad and ('Event predicate fails' in s)==lost and (g=='yes')==(lost and not bad),(i,s,g)
 assert not errors,errors
 print('PASS',width,'all controls, no overflow and all 256 outcomes')
