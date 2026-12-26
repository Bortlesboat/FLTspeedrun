export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS; export PATH=$HOME/.elan/bin:$PATH
timeout 900 python3 -u gd.py OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Arch.lean $OUT/r 600
