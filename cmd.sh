pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/gd2; echo 'work/' > $OUT/gd2/.gitignore
export GOLF_JOBS=6 GOLF_CMDS=3 GOLF_THREADS=4
BN=$(tail -1 cmd.sh | awk '{print $3}')
python3 -u full.py best | tail -3
while read f; do
  for k in $(seq 60); do timeout 9000 python3 -u gdrun.py $OUT/gd2 best 7000 $f; [ $? = 75 ] || break; done
done < gd2$BN.txt
# 1798294521 n
