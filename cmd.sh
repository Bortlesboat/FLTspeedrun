pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs GOLF_CLASS=deep; mkdir -p $GOLF_LOGS $OUT/dp; echo 'work/' > $OUT/dp/.gitignore
export GOLF_JOBS=6 GOLF_CMDS=4 GOLF_THREADS=4
python3 -u errs1.py best5 OAI/M93.lean 12
timeout 14000 python3 -u gdrun.py $OUT/dp best5 13000 OAI/M41.lean 0 6
# 1798313838 kk
