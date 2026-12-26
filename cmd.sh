export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/ctx; export PATH=$HOME/.elan/bin:$PATH
xargs -P 4 -n 1 timeout 900 python3 -u dump.py $OUT/ctx < files.txt
