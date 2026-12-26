pkill -9 -x lean; pkill -9 -f "python3 -u"; sleep 1
export NP=4; python3 -u allp3.py; mkdir -p $OUT/out3; cp out3/* $OUT/out3/; python3 -u allstart.py | tail -60
# 1798288427 k
