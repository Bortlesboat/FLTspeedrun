pkill -9 -x lean; pkill -9 -x lake; pkill -9 -f "python3 -u"; sleep 1
export PATH=$HOME/.elan/bin:$PATH
B=$(python3 -c "import golf; print(golf.PROOF)")/.lake/build/lib/lean
S=$PWD/sh$RANDOM; mkdir -p $S; cp -al $B $S/lib; export FLT_BUILD=$S/lib
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())")
rm -f $S/lib/FLT/Terms.*; ls $S/lib | head -5
(time timeout 600 lean --json -DautoImplicit=false -o $S/lib/FLT/Terms.olean best6/FLT.Terms.lean) 2>&1 | python3 play/gt.py | head -40
export S; go() { f=$1; (time timeout 900 lean --json -DautoImplicit=false best6/$f) 2>&1 | python3 play/gt.py > $S/$f.txt; echo "$f $(grep -c '!!' $S/$f.txt) errors $(grep real $S/$f.txt)"; }
export -f go
L="OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast.lean OAI.M264.lean OAI.M38.lean OAI.M40.lean OAI.M31.lean FLT.lean OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskBasic.lean"; [ "$L" = all ] && L=$(cd best6; grep -l "By.bound\|By.rates\|Diagonal.Scale\|Beal.Rate" *.lean | grep -v FLT.Terms)
echo $L | tr ' ' '\n' | xargs -P 4 -I{} bash -c 'go {}'
for f in $L; do grep -q '!!' $S/$f.txt && { echo "=== $f"; head -c 6000 $S/$f.txt; }; done; echo SHADOW DONE
# 1798311014 z
