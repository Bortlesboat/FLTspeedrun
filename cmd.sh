pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs GOLF_CLASS=deep; mkdir -p $GOLF_LOGS $OUT/dp; echo 'work/' > $OUT/dp/.gitignore
export GOLF_JOBS=6 GOLF_CMDS=4 GOLF_THREADS=4
BN=$(tail -1 cmd.sh | awk '{print $3}')
while read f k n; do
  for j in $(seq 60); do timeout 14000 python3 -u gdrun.py $OUT/dp best5 13000 $f $k $n; [ $? = 75 ] || break; done
done < dp$BN.txt
# 1798313440 mm
