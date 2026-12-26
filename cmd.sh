pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/td
BN=$(tail -1 cmd.sh | awk '{print $3}')
xargs -P 3 -n 1 timeout 2400 python3 -u treedump.py $OUT/td best7 < td$BN.txt; echo TD DONE
# 1798314296 gg
