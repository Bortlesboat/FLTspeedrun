pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/tinfo
BN=$(tail -1 cmd.sh | awk '{print $3}')
xargs -P 3 -n 1 timeout 1500 python3 -u tinfo.py $OUT/tinfo best < ti$BN.txt
# 1798290592 b
