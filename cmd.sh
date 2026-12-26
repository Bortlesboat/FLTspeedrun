export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
xargs -P 3 -n 1 timeout 1500 python3 -u p1.py $OUT/p1 < part3.txt
