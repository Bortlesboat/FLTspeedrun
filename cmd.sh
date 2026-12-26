pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/inla
export GOLF_JOBS=6 GOLF_CMDS=4 GOLF_THREADS=4
BN=$(tail -1 cmd.sh | awk '{print $3}')
while read f; do timeout 1500 python3 -u inl.py $OUT/inla best 1200 $f; done < inla$BN.txt
# 1798294017 c
