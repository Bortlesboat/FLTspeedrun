pkill -9 -x lean 2>/dev/null; pkill -9 -f "python3 -u" 2>/dev/null; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())"):$PWD/play
cd play; for f in $(cat files.txt); do (echo "== $f"; (time timeout 1500 lean -DmaxHeartbeats=1600000 $f) 2>&1 | python3 gl.py) > $OUT/goals_$f.txt & done; wait; wc $OUT/goals_*; grep -c error $OUT/goals_*
# 1798303162 m
