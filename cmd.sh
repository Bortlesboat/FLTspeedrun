pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/gdt; echo 'work/' > $OUT/gdt/.gitignore
export GOLF_JOBS=5 GOLF_CMDS=2 GOLF_THREADS=4
timeout 600 python3 -u gdrun.py $OUT/gdt best 150 OAI/M151.lean; tail -c 600 $OUT/logs/*M151*; uptime
# 1798292290 b
