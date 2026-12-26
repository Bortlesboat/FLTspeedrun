pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH; export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS
BN=$(tail -1 cmd.sh | awk '{print $3}'); read D REF OD < chkarg.txt
B=$(python3 -c "import golf; print(golf.PROOF)")/.lake/build/lib/lean
S=$PWD/shc; if [ ! -d $S/lib ]; then mkdir -p $S; cp -al $B $S/lib; fi; export FLT_BUILD=$S/lib
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
if ! cmp -s $D/FLT.Terms.lean $S/Terms.done; then
rm -f $S/lib/FLT/Terms.*
timeout 600 lean -DautoImplicit=false -o $S/lib/FLT/Terms.olean $D/FLT.Terms.lean | grep error | head; cp $D/FLT.Terms.lean $S/Terms.done; fi
[ -s chk9$BN.txt ] && python3 -u chk.py $D $REF $OUT/$OD $(cat chk9$BN.txt)
mkdir -p $OUT/ti9; xargs -P 3 -n 1 timeout 1500 python3 -u tinfo2.py $OUT/ti9 $D < ti9$BN.txt
echo TI9 DONE
# 1798316271 ff
