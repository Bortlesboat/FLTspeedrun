export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
F=OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean
LEAN_PATH=$(python3 -c "import golf;print(golf.lean_path())") lean Golf.lean 2>&1 | head -40
GOLF_DEBUG=1 GOLF_ONLY=133,34,60,61,62,63 timeout 170 python3 -u gd.py $F $OUT/r 100
