"""Run a command at below-normal priority; children inherit it.  lowrun.py [--cwd DIR] [--log FILE] -- cmd args"""
import subprocess, sys, time
a=sys.argv[1:]; cwd=None; log=None
while a and a[0]!='--':
    k=a.pop(0); v=a.pop(0)
    if k=='--cwd': cwd=v
    if k=='--log': log=v
a=a[1:]
t=time.time()
out=open(log,'wb') if log else None
p=subprocess.Popen(a,cwd=cwd,stdout=out,stderr=subprocess.STDOUT if out else None,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS)
rc=p.wait()
print(f'exit {rc} after {time.time()-t:.0f}s')
sys.exit(rc)
