pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/p4
xargs -P 3 -n 1 timeout 3000 python3 -u p4.py $OUT/p4 < r4i.txt; free -g | head -2
# 1798259616 i
