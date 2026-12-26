export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
timeout 900 python3 -u gd.py OAI/M264.lean $OUT/r 600
