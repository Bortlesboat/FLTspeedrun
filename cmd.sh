pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/mv1; echo 'work/' > $OUT/mv1/.gitignore
export GOLF_JOBS=6 GOLF_CMDS=4 GOLF_THREADS=4 GOLF_CLASS=mv
BN=$(tail -1 cmd.sh | awk '{print $3}')
while read f; do
  for k in $(seq 30); do timeout 5000 python3 -u gdrun.py $OUT/mv1 cur 4000 $f; [ $? = 75 ] || break; done
done < mv$BN.txt
# 1798297435 j
