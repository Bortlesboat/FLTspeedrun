pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/gd1; echo 'work/' > $OUT/gd1/.gitignore
export GOLF_JOBS=3 GOLF_CMDS=2 GOLF_THREADS=3
BN=$(tail -1 cmd.sh | awk '{print $3}'); free -g | head -2
xargs -P 2 -n 1 timeout 4500 python3 -u gdrun.py $OUT/gd1 best 3000 < gd1$BN.txt; free -g | head -2
# 1798288840 q
