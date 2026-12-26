pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
timeout 1500 lean --run Uses.lean OAI.M147 OAI.M264 OAI.M274 OAI.M278 OAI.NumberTheory.Beal.Rate.Tactic > $OUT/uses.txt 2> $OUT/uses.err; tail -5 $OUT/uses.err; grep -c RATES $OUT/uses.txt
# 1798298595 t
