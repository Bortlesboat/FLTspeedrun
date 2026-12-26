pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/tinfo2
BN=$(tail -1 cmd.sh | awk '{print $3}')
xargs -P 3 -n 1 timeout 1500 python3 -u tinfo2.py $OUT/tinfo2 best < ti2$BN.txt
# 1798295069 g
