pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/fix7; echo 'work/' > $OUT/fix7/.gitignore
[ -d /mnt/w/old ] && export FLT_BUILD=/mnt/w/old/lib/lean
BN=$(tail -1 cmd.sh | awk '{print $3}')
xargs -P 4 -n 1 timeout 5000 python3 -u fix3.py $OUT/fix7 < r7$BN.txt; free -g | head -2
# 1798289565 a
