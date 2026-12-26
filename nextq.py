"""nextq.py "all benches" "free benches" [size]: files that became ready since the last call go to the free benches (gd3)"""
import json, os, subprocess, sys
import golf
g=lambda *a: subprocess.run(['git',*a],cwd='E:/oss/flt-cmd',capture_output=True).stdout.decode('utf-8','replace')
Q=json.load(open('queued.json')) if os.path.exists('queued.json') else open('ready.txt').read().split()+open('ready2.txt').read().split()
names={f.replace('/','.'):f for f in golf.files()}; R=set()
for b in sys.argv[1].split():
    for sub in ('mv1',):
        for f in g('ls-tree','-r','--name-only','fork/lab-out-'+b,sub+'/new/').split('\n'):
            if f.endswith('.lean'): R.add(names[os.path.basename(f)])
R|={'OAI/NumberTheory/Beal/JetBounds/Aligned.lean','OAI/NumberTheory/Transcendence/Schanuel/TensorHeight/Signs.lean'}
new=[f for f in sorted(R) if f not in Q and f not in golf.frozen()]
open('ready3.txt','w',newline='\n').write('\n'.join(new)+'\n'); json.dump(Q+new,open('queued.json','w')); print(len(new),new)
subprocess.run([sys.executable,'-X','utf8','gdq.py','gd3','best2',sys.argv[3] if len(sys.argv)>3 else '8000',sys.argv[2],'ready3.txt'])
