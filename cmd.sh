pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/fix6; echo 'work/' > $OUT/fix6/.gitignore
xargs -P 4 -n 1 timeout 5000 python3 -u fix3.py $OUT/fix6 < r6j.txt; free -g | head -2
# 1798288200 j
