export PATH=$HOME/.elan/bin:$PATH
S=$(ls -td $PWD/sh*/ | head -1); S=${S%/}; export FLT_BUILD=$S/lib
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
ls -la $S/lib/FLT/Terms.olean; (time timeout 600 lean --json -DautoImplicit=false play/SFdbg.lean) 2>&1 | python3 play/gt.py | tail -60
# 1798311609 z
