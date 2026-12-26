pkill -9 -x lean 2>/dev/null; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
cd play; for k in a b c d e; do (time timeout 300 lean --json -DautoImplicit=false PerfV$k.lean) 2>&1 | python3 gt.py > $OUT/pv$k.txt & done; wait
for k in a b c d e; do echo "=== $k"; head -c 3000 $OUT/pv$k.txt; done
# 1798310644 v
