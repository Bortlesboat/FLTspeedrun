pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/p1
timeout 3000 python3 -u p1.py $OUT/p1 OAI/NumberTheory/Beal/Jets/WittScale.lean & 
for i in $(seq 60); do sleep 20; free -m | sed -n 2p | cut -c1-60; pgrep -x lean > /dev/null || break; done; wait; tail -c 600 $GOLF_LOGS/*WittScale*.stderr
# 1798259617 k
