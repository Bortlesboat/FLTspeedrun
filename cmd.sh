pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/sm $OUT/vs; echo 'work/' > $OUT/sm/.gitignore; echo 'work/' > $OUT/vs/.gitignore
timeout 3000 python3 -u sm.py $OUT/sm best5 1200 OAI/M93.lean 2>&1
mkdir -p smd; cp $OUT/sm/new/*.lean smd/ 2>/dev/null
timeout 3000 python3 -u vs.py $OUT/vs smd 1200 OAI/M93.lean 2>&1
# 1798313462 z
