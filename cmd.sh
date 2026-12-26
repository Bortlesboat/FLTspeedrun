export GOLF_LOGS=$OUT/logs; mkdir -p $GOLF_LOGS $OUT/ctx; export PATH=$HOME/.elan/bin:$PATH
LEAN_PATH=$(python3 -c "import golf;print(golf.lean_path())") lean Golf.lean 2>&1 | head -40
F=OAI/NumberTheory/Transcendence/Shared/SpectralBooks/Fermion.lean
timeout 80 python3 -u dump.py $OUT/ctx $F; ls -la $OUT/ctx
