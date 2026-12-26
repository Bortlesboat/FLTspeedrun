pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/i2t
export GOLF_JOBS=6 GOLF_CMDS=4 GOLF_THREADS=4
for f in OAI/NumberTheory/Beal/Jets/WittScale.lean OAI/M40.lean; do timeout 1000 python3 -u inl2.py $OUT/i2t best 900 $f; done
# 1798295599 l
