pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS
export GOLF_JOBS=5 GOLF_DEBUG=1
for f in OAI/M93.lean OAI/M208.lean OAI/NumberTheory/Transcendence/Tensor/Diagonal/SoupFast.lean; do timeout 400 python3 -u mvt.py $f 200; done
# 1798297446 t
