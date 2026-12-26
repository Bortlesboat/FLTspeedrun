pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/vs; echo 'work/' > $OUT/vs/.gitignore
timeout 3000 python3 -u vs.py $OUT/vs best5 1500 OAI/M93.lean 2>&1 | tail -150
# 1798312293 v
