pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/inlt
export GOLF_JOBS=4 GOLF_CMDS=3
BN=$(tail -1 cmd.sh | awk '{print $3}')
case $BN in e) F=OAI/NumberTheory/Beal/Sensor/Trajectory.lean;; h) F=OAI/M203.lean;; n) F=OAI/NumberTheory/Beal/Gauss/Sign.lean;; g) F=OAI/M203.lean;; esac
timeout 900 python3 -u inl.py $OUT/inlt best 600 $F
# 1798293795 g
