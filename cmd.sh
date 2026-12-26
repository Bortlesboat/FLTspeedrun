export PATH=$HOME/.elan/bin:$PATH
python3 - <<'P'
import golf,os,subprocess,time
t=time.time(); r=subprocess.run(["lean","Golf.lean"],env=dict(os.environ,LEAN_PATH=golf.lean_path()),capture_output=True,text=True)
print((r.stdout+r.stderr)[-3000:],'exit',r.returncode,round(time.time()-t),'s')
P
