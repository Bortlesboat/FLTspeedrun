pkill -9 -x lean; pkill -9 -f "python3 -u"; export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
cd play; (time timeout 600 lean -DautoImplicit=false Play.lean) 2>&1 | cut -c1-900 | head -150
# 1798300852 n
