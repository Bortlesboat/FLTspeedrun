pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/ns; echo 'work/' > $OUT/ns/.gitignore
python3 -c "import golf; print('\n'.join(f for f in golf.files() if f not in golf.frozen() and f.startswith('OAI/')))" > /tmp/all.txt; wc -l /tmp/all.txt
xargs -P 4 -n 1 timeout 3000 python3 -u nosimp.py $OUT/ns best drop.json < /tmp/all.txt
# 1798292585 l
