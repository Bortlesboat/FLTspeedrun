export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
F=OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean
GOLF_DEBUG=1 GOLF_ONLY=133 timeout 170 python3 -u gd.py $F $OUT/r 150
