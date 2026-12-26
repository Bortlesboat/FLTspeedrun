pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; mkdir -p $OUT/dead; echo 'work/' > $OUT/dead/.gitignore
BN=$(tail -1 cmd.sh | awk '{print $3}')
xargs -P 4 -n 1 timeout 5000 python3 -u deadtest.py $OUT/dead best dead.json < dt$BN.txt
# 1798290497 g
