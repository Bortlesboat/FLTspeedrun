pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/gd6; echo 'work/' > $OUT/gd6/.gitignore
export GOLF_JOBS=6 GOLF_CMDS=3 GOLF_THREADS=4
for j in $(seq 60); do timeout 14000 python3 -u gdrun.py $OUT/gd6 best6 3000 FLT/Terms.lean 0 1; [ $? = 75 ] || break; done
# 1798309986 v
