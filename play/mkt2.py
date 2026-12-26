import sys; sys.path.insert(0,'E:/oss/flt-tools'); import os; os.chdir('E:/oss/flt-tools'); import golf
R,S=sys.argv[1:3]
for f in (R,S): print(f, golf.count(open('play/'+f,encoding='utf8').read()))
t=open('best4/FLT.Terms.lean',encoding='utf8').read(); i=t.index('noncomputable def l :='); i=t.rindex('section\nopen Filter Real',0,i)
open('play/Terms2.lean','w',encoding='utf8',newline='\n').write(t[:i].replace('class FiniteNE (α : Sort*) : Prop where','class FiniteNE α where')+open('play/'+R,encoding='utf8').read()+open('play/'+S,encoding='utf8').read())
