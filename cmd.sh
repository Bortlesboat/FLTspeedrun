pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; export REDO=1; mkdir -p $GOLF_LOGS $OUT/p1
xargs -P 4 -n 1 timeout 1800 python3 -u p1.py $OUT/p1 < p1rd.txt; free -g | head -2
# 1798261408 d
