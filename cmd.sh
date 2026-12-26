pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH
B=$(python3 -c "import golf; print(golf.PROOF)")/.lake/build/lib/lean
S=$PWD/shc; if [ ! -d $S/lib ]; then mkdir -p $S; cp -al $B $S/lib; fi; export FLT_BUILD=$S/lib
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
rm -f $S/lib/FLT/Terms.*
(time timeout 600 lean --json -DautoImplicit=false -o $S/lib/FLT/Terms.olean best7/FLT.Terms.lean) 2>&1 | python3 play/gt.py | head -40
python3 -u chk.py best7 best6 $OUT/chk7
# 1798314699 z
