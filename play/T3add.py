t=open('T2.lean',encoding='utf8').read()
import re
t=re.sub(r'      trace "L\d R\d+"\n','',t)
open('T3.lean','w',encoding='utf8',newline='\n').write(t)
