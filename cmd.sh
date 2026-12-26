pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/p1; free -g
(while true; do sleep 60; free -m | tail -2 | tr '\n' ' '; done) &
timeout 7000 python3 -u p1.py $OUT/p1 OAI/NumberTheory/Beal/Jets/WittScale.lean; kill %1
# 1798290627 p
