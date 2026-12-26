pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/mv1
export GOLF_JOBS=6 GOLF_CMDS=4 GOLF_THREADS=4
BN=$(tail -1 cmd.sh | awk '{print $3}')
f=$(grep "^$BN " fixgd.txt | cut -d' ' -f2); d=$(echo $f | tr / .)
python3 -u gdrun.py $OUT/gd2 best 1 $f
cp $OUT/gd2/new/$d cur/$d && GOLF_CLASS=mv timeout 3000 python3 -u gdrun.py $OUT/mv1 cur 2500 $f
# 1798298404 b
