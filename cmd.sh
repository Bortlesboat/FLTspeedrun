pkill -9 -x lean; pkill -9 -f "python3 -u p[0-9]"; sleep 1
export PATH=$HOME/.elan/bin:$PATH
python3 - <<'P'
import golf,os,subprocess,time
t=time.time(); r=subprocess.run(["lean","Golf.lean"],env=dict(os.environ,LEAN_PATH=golf.lean_path()),capture_output=True,text=True)
print((r.stdout+r.stderr)[-3000:],'exit',r.returncode,round(time.time()-t),'s')
P
export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS
timeout 300 python3 -u p1.py $OUT/p1x OAI/M203.lean
