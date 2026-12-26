export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
timeout 300 python3 -u p1.py $OUT/p1 OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean
