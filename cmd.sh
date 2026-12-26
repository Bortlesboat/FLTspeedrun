pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH
free -g | head -3; python3 -u full.py best_d
# 1798291884 m
