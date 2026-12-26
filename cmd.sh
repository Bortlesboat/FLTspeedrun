pkill -9 -x lean 2>/dev/null; pkill -9 -f "python3 -u" 2>/dev/null; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())"):$PWD/play
cd play; (time timeout 600 lean -o RatesOld.olean RatesOld.lean) 2>&1 | cut -c1-600 | head -50
for f in $(cat files.txt); do echo "== $f"; (time timeout 1500 lean -DmaxHeartbeats=400000 $f) 2>&1 | cut -c1-1500 | python3 lerr.py | head -${N:-400}; done
# 1798301679 v
