cd $FLT_ROOT/proof-tokens/.lake/packages/mathlib 2>/dev/null || cd $(find / -type d -path "*packages/mathlib" -maxdepth 8 2>/dev/null | head -1); pwd
grep -rlE "[Pp]rime ?[Nn]umber ?[Tt]heorem|PNT" Mathlib | head -20
echo ---; grep -rnE "theorem|lemma" Mathlib/NumberTheory/Chebyshev.lean | cut -c1-200 | head -80
echo ---; ls Mathlib/NumberTheory/LSeries Mathlib/NumberTheory/Harmonic | head -80
# 1798308617 n
