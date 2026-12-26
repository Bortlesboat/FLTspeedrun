export PATH=$HOME/.elan/bin:$PATH
python3 - <<'P'
import golf,os,subprocess,time
t=time.time(); r=subprocess.run(["lean","Cmp.lean"],env=dict(os.environ,LEAN_PATH=golf.lean_path()),capture_output=True,text=True)
print((r.stdout+r.stderr)[-3000:],'exit',r.returncode,round(time.time()-t),'s')
P
export PATH=$HOME/.elan/bin:$PATH; pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS
mkdir -p $OUT/fix; echo 'work/' > $OUT/fix/.gitignore
printf "%s\n" OAI/M246.lean OAI/M203.lean OAI/NumberTheory/Beal/Segre/Thermal.lean OAI/NumberTheory/Beal/JetBounds/Taper.lean OAI/NumberTheory/Beal/Degree/ExposedDeterminant.lean | xargs -P 3 -n 1 timeout 1500 python3 -u fix3.py $OUT/fix; free -g | head -2
# 1798258801 h
