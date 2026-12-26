export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf;print(golf.lean_path())")
timeout 900 lean --run Dead.lean fermatLastTheorem > $OUT/dead.jsonl; wc -l $OUT/dead.jsonl; head -c 600 $OUT/dead.jsonl
# 1798290262 s
