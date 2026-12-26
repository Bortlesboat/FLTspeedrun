export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS
export PATH=$HOME/.elan/bin:$PATH
free -g | head -2; nproc
time lean --version
time LEAN_PATH=$(python3 -c "import golf;print(golf.lean_path())") lean Golf.lean 2>&1 | head -60
