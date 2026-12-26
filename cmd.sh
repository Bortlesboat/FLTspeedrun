pkill -9 -x lean 2>/dev/null; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())"):$PWD/play
cd play; (time timeout 600 lean --json -DautoImplicit=false Terms2.lean) 2>&1 | python3 gt.py | head -200
# 1798308912 m
