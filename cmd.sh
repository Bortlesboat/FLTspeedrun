export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS
LEAN_PATH=$(python3 -c "import golf;print(golf.lean_path())") lean Golf.lean 2>&1 | head -20
timeout 200 python3 -u t5.py
# 1798290160 t
