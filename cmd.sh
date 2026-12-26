pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/ss; echo 'work/' > $OUT/ss/.gitignore
BN=$(tail -1 cmd.sh | awk '{print $3}')
while read f; do timeout 7000 python3 -u simpset.py $OUT/ss best7 $f 5000; done < ss$BN.txt
# 1798314995 gg
