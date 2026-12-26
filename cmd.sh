export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
python3 t3.py OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean 40; cat $GOLF_LOGS/*Fermion.stderr | head -5; free -g | head -2
