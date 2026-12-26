export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
cd play; (time timeout 900 lean Rules.lean) 2>&1 | head -200
# 1798310655 z
