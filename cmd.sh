pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/inl2
export GOLF_JOBS=6 GOLF_CMDS=4 GOLF_THREADS=4
BN=$(tail -1 cmd.sh | awk '{print $3}')
while read f; do timeout 1500 python3 -u inl2.py $OUT/inl2 best 1200 $f; done < inl2$BN.txt
# 1798297139 c
