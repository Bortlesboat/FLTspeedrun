pkill -9 -x lean 2>/dev/null; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
cd play; grep -n "theorem addA" AddT.lean | cut -c1-30; (time timeout 300 lean --json -DautoImplicit=false AddT.lean) 2>&1 | python3 gt.py
# 1798310715 v
