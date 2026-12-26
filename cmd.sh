export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
GOLF_TRACE=55 timeout 200 python3 -u gd.py OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean $OUT/r 75
