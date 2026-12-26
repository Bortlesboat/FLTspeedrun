pkill -9 -x lean 2>/dev/null; pkill -9 -f "python3 -u" 2>/dev/null; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())"):$PWD/play
cd play; (time timeout 600 lean -o BoundOld.olean BoundOld.lean) 2>&1 | cut -c1-900 | python3 lerr.py | head -50
for f in OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast.lean; do (time timeout 1500 lean --json $f) 2>&1 | python3 gt.py > $OUT/try_$f.txt & done; wait; wc -l $OUT/try_*; for f in FILES; do echo "=== $f"; head -100 $OUT/try_$f.txt; done
# 1798306878 m
