pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
mkdir -p $OUT/fix; echo 'work/' > $OUT/fix/.gitignore
printf '%s\n' OAI/M149.lean OAI/M246.lean OAI/NumberTheory/Beal/Mean/Refine.lean | xargs -P 3 -n 1 timeout 1500 python3 -u fix3.py $OUT/fix; free -g | head -2
# 1798257739 h
