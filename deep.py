"""deep.py: (used by gdrun.py with GOLF_CLASS=deep) at every step of every proof: one first step out of a long list,
then automatic closing steps for each goal that it leaves; and the strong closing steps with a high limit."""
import os, re, time
import gd, golf
from gd import cost, STAT, POOL2, SEM, request, Command

OPEN = ["ext", "constructor", "congr", "intro", "intros", "funext _", "split", "simp", "simp at *", "norm_num", "push_cast", "field_simp", "ring_nf",
        "by_contra!", "symm", "gcongr", "left", "right", "exfalso", "contrapose!", "apply le_antisymm", "dsimp", "norm_cast", "push_neg", "subst_vars",
        "simp only [*]", "simp [*]", "convert_to _", "refine Finset.sum_congr rfl J", "split_ifs", "refine ⟨_, J⟩", "refine ⟨J, _⟩", "use J", "classical", "ext; constructor"]
CLOSE = ["assumption", "rfl", "simp", "omega", "positivity", "norm_num", "linarith", "ring", "simp_all", "grind", "gcongr", "tauto", "fun_prop", "field_simp", "nlinarith", "simpa", "infer_instance"]
STRONG = ["grind", "simp_all", "nlinarith", "simp", "omega", "linarith", "tauto"]
MIN = int(os.environ.get('DEEP_MIN', '5')); SCALE = float(os.environ.get('DEEP_SCALE', '1'))


class Deep(Command):
    def closers(self, q):
        i = 0
        while i < len(q.items) and self.left() > 0:
            m = self.tail(q, i)
            if m is None: i += 1; continue
            it = q.items[i]; last = q.items[m]
            tc = sum(x.total() for x in q.items[i:m + 1]) + sum(x.sep.count(";") for x in q.items[i + 1:m + 1])
            if tc < MIN: i += 1; continue
            s, col = it.s, it.col; best = None; t0 = time.time()
            hs = [h for h in self.hints(it.a, last.b)]
            lst = f"[{', '.join(hs[:9])}]" if hs else ""
            strong = list(STRONG) + ([f"{f} {lst}" for f in ("grind", "simp_all", "simp", "nlinarith", "linarith", "simpa")] if lst else [])
            strong = [j for j in strong if cost(j) < tc]
            rs = list(POOL2.map(lambda c: (c, self.local(s, last.e, col, c, 90000 if tc >= 8 else 40000, True)), strong))
            ok = [(cost(c), r["ms"], c) for c, r in rs if r["ok"]]
            if ok: best = min(ok); STAT["strong hit"] += 1
            op = list(OPEN)
            for h in hs[:9]: op += [f"rw [{h}]", f"rw [← {h}]", f"simp [{h}]", f"apply {h}", f"have := {h}", f"convert {h}", f"unfold {h}", f"cases {h}", f"simp at {h}", f"apply {h}.trans", f"obtain ⟨⟩ := {h}", f"rw [{h}] at *", f"simp_rw [{h}]", f"apply_fun {h}"]
            if len(hs) > 1: op += [f"simp {lst}", f"simp_all {lst}", f"rw {lst}", f"simp_rw {lst}"]
            if len(hs) <= 5: op += [f"rw [{a}, {b}]" for a in hs for b in hs if a != b]
            lim = (best[0] if best else tc) - 1
            op = [o for o in dict.fromkeys(op) if cost(o) < lim]
            cl = CLOSE + [f"exact {h}" for h in hs[:7]] + ([f"simp {lst}", f"grind {lst}"] if len(hs) > 1 else [])
            if lim >= 2:
                bud = int(min(60000, 4000 + 700 * tc) * SCALE)
                with SEM: r = request(self.w, {"op": "pairs", "i": self.i, "s": s, "openers": op, "closers": cl, "hb1": 15000, "hb2": 10000, "budget": bud, "cases": 1}, bud / 1000 + 60)
                STAT["pairs"] += 1; STAT["pairs ms"] += r.get("ms", 0); STAT["pairs open"] += r.get("opened", 0); STAT["pairs n"] += r.get("n", 0)
                cand = []
                for o, c in r.get("hits", []):
                    ls = [o] + c; cand.append("\n".join(" " * col * (j > 0) + x for j, x in enumerate(ls)))
                    if len(c) > 1 and len(set(c)) == 1: cand.append(f"{o} <;> {c[0]}")
                    if len(c) > 2:
                        z = max(set(c), key=c.count); cand.append(f"{o} <;> first | {z} | " + " | ".join(x for x in dict.fromkeys(c) if x != z))
                cand = sorted((cost(x), x) for x in dict.fromkeys(cand)); cand = [x for x in cand if x[0] <= lim]
                if cand: STAT["pairs cand"] += 1
                for c, x in cand[:6]:
                    r = self.local(s, last.e, col, x, 200000, True)
                    if r["ok"]: best = (c, r["ms"], x); STAT["pairs hit"] += 1; break
            if best and best[0] < tc:
                c = self.shrink_text(s, last.e, col, best[2]); old = "".join(x.sep + x.render() for x in q.items[i:m + 1])
                print("HIT %d -> %d %dms %s :: %s <= %s" % (tc, cost(c), best[1], (self.c["consts"] or ["?"])[0][-50:], " ; ".join(c.split("\n")), " ".join(old.split())[:160]), flush=True)
                self.replace_tail(q, i, m, c, "deep " + c.split()[0], tc - cost(c), s)
            i += 1

    def block(self, q):
        if self.left() <= 0: return
        self.closers(q)
        for it in q.items:
            if not it.fresh:
                for x in it.atoms:
                    if x.seq: self.block(x.seq)

    def run(self):
        for x in list(self.top):
            if x.seq: self.block(x.seq)
        return self.finish()
