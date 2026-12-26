pkill -9 -x lean 2>/dev/null; pkill -9 -f "python3 -u" 2>/dev/null; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())"):$PWD/play
cd play; rm -f $OUT/try_*; (time timeout 600 lean -o BoundOld.olean BoundOld.lean) 2>&1 | cut -c1-900 | python3 lerr.py | head -50
for f in HB_OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast.lean; do (time timeout 1500 lean --json -DmaxHeartbeats=1600000 $f) 2>&1 | python3 gt.py > $OUT/try_$f.txt & done; wait
for f in HB_OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast.lean; do echo "=== $f"; head -100 $OUT/try_$f.txt; done
# 1798307467 m
