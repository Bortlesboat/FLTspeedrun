export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH; rm -f $OUT/p1/*.json; free -g | head -2
xargs -P 3 -n 1 timeout 1800 python3 -u p1.py $OUT/p1 < qf.txt; free -g | head -2
# 1798255784 f
