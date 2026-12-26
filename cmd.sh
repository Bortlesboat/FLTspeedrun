export PATH=$HOME/.elan/bin:$PATH
export LEAN_PATH=$(python3 -c "import golf; print(golf.lean_path())"):$PWD/play
cat > /tmp/t.lean <<'E2'
theorem foo (a b : Nat) (h : a = b) : b = a := by
  trace_state; exact h.symm
E2
lean /tmp/t.lean | cat -A | head; head -12 play/gl.py
# 1798303518 m
