pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH
python3 -u simptrace.py $OUT none 0 1
# 1798311398 v
