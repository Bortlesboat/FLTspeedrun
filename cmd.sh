pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH
T=$PWD; cd $FLT_ROOT/proof-tokens && lake env lean --run $T/Unused.lean FLT > $OUT/unused.jsonl 2> $OUT/unused.err; wc -l $OUT/unused.jsonl; head -c 600 $OUT/unused.err
# 1798293794 c
