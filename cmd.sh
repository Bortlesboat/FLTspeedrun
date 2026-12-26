export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
timeout 100 python3 -u t4.py OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean
