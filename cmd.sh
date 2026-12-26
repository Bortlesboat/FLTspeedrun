pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS
export GOLF_JOBS=5 GOLF_DEBUG=1
timeout 900 python3 -u mvt.py OAI/M208.lean 600
# 1798296702 u
