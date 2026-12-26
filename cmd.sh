pkill -9 -x lean 2>/dev/null; pkill -9 -f "python3 -u"; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
cd play; for f in ArchT M147T; do (time timeout 600 lean --json -DautoImplicit=false $f.lean) 2>&1 | python3 gt.py > $OUT/at_$f.txt & done; wait; for f in ArchT M147T; do echo "== $f"; head -c 5000 $OUT/at_$f.txt; done
# 1798311031 v
