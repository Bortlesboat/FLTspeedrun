pkill -9 -x lean 2>/dev/null; pkill -9 -f "python3 -u" 2>/dev/null; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())"):$PWD/play
cd play; (time timeout 600 lean -o BoundOld.olean BoundOld.lean) 2>&1 | cut -c1-900 | python3 lerr.py | head -50
f=$(grep SoupFast files.txt); (time timeout 2400 lean --json -DmaxHeartbeats=1600000 -DmaxRecDepth=5000 $f) 2>&1 | python3 gt.py
# 1798306385 h
