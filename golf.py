"""Offline search driver.  Talks to Golf.lean (one process per Lean file) and counts tokens with
the judge's own lexer.  Accepted edits are kept per file in a json log and written back at the end."""
import json, os, queue, re, subprocess, sys, threading, time, hashlib
from concurrent.futures import Future

ROOT = os.environ.get("FLT_ROOT", "E:/oss/flt-golf")
PROOF = os.path.join(ROOT, "proof-tokens").replace("\\", "/")
TOOLS = os.path.dirname(os.path.abspath(__file__)).replace("\\", "/")
LOGS = os.environ.get("GOLF_LOGS", os.path.join(TOOLS, "log"))
os.makedirs(LOGS, exist_ok=True)
sys.path.insert(0, os.path.join(ROOT, "judge"))
import flttokens as F

R = F.rules()
OPEN = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "@[": "]", "⦃": "⦄", "#[": "]", "![": "]", "!![": "]", "%[": "]"}
CLOSE = {")", "]", "}", "⟩", "⦄"}


class _Open(dict):
    """Also the symbols that end in a bracket: `T(`, `Gal(`, `ℂ_[`, `∑[` ..."""
    def __contains__(self, s):
        return dict.__contains__(self, s) or (len(s) > 1 and s[-1] in "([{⟨" )

    def __missing__(self, s):
        return {"(": ")", "[": "]", "{": "}", "⟨": "⟩"}[s[-1]]


OPEN = _Open(OPEN)


def toks(text):
    """[(start, end, cost, string)] in characters of text."""
    return [(t[1], t[2], t[3], text[t[1]:t[2]]) for t in F.Lexer(text, R).tokens()]


GLUED = {"]:": ("]", ":"), "}(": ("}", "("), "|_": ("|", "_")}


def ltoks(text):
    """Like toks, but symbols that only the counter reads as one are given as Lean reads them."""
    out = []
    for a, b, c, s in toks(text):
        if s in GLUED:
            x, y = GLUED[s]
            out += [(a, a + len(x), 1, x), (a + len(x), b, 0, y)]
        else:
            out.append((a, b, c, s))
    return out


def count(text):
    return F.count_text(text, R)[0]


def lean_path():
    """The compiled Mathlib packages and this project's own compiled files (no `lake env`: it waits
    for a running build)."""
    pk = os.path.join(PROOF, ".lake", "packages")
    out = [os.path.join(pk, p, ".lake", "build", "lib", "lean") for p in sorted(os.listdir(pk))]
    out = [p for p in out if os.path.isdir(p)] + [os.environ.get("FLT_BUILD", os.path.join(PROOF, ".lake", "build", "lib", "lean"))]
    return os.pathsep.join(os.path.abspath(p) for p in out)


def files():
    out = []
    for r, d, fs in os.walk(PROOF):
        d[:] = [x for x in d if x != ".lake"]
        for f in fs:
            if f.endswith(".lean"):
                out.append(os.path.relpath(os.path.join(r, f), PROOF).replace("\\", "/"))
    return sorted(out)


def frozen():
    s = set()
    for l in open(os.path.join(ROOT, "judge/tokens/frozen_files.txt"), encoding="utf-8"):
        if l.strip() and not l.startswith("#"):
            for w in l.split():
                if w.endswith(".lean"):
                    s.add(w.replace("proof-tokens/", ""))
    return s


class Worker:
    def __init__(self, rel, threads=4, path=None):
        self.rel = rel
        self.path = path or os.path.join(PROOF, rel)
        self.raw = open(self.path, "rb").read()
        self.text = self.raw.decode("utf-8")
        mod = rel[:-5].replace("/", ".")
        env = dict(os.environ, LEAN_PATH=lean_path(), LEAN_NUM_THREADS=str(threads))
        self.err = open(os.path.join(LOGS, mod + ".stderr"), "wb")
        self.p = subprocess.Popen(["lean", "--run", os.path.join(TOOLS, "Golf.lean"), self.path, mod],
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.err, env=env, cwd=TOOLS,
                                  creationflags=getattr(subprocess, "BELOW_NORMAL_PRIORITY_CLASS", 0))
        self.fut = {}
        self.n = 0
        self.q = queue.Queue()
        self.lock = threading.Lock(); self.out = threading.Lock()
        threading.Thread(target=self._read, daemon=True).start()
        self.info = self.q.get(timeout=1800)
        assert self.info and self.info["op"] == "loaded", self.info
        self.send({"op": "cmds"})
        self.cmds = []
        while True:
            m = self.q.get(timeout=600)
            if m.get("op") == "end":
                break
            m["text"] = self.raw[m["start"]:m["stop"]].decode("utf-8")
            self.cmds.append(m)

    def _read(self):
        for line in self.p.stdout:
            try:
                m = json.loads(line)
            except Exception:
                print("lean says:", line.decode("utf-8", "replace").rstrip()[:300], flush=True)
                continue
            if not isinstance(m, dict):
                continue
            if "id" in m:
                with self.lock:
                    f = self.fut.pop(m["id"], None)
                if f:
                    f.set_result(m)
            else:
                self.q.put(m)
        self.q.put(None)
        with self.lock:
            for f in self.fut.values():
                f.set_result({"ok": False, "err": ["worker died"], "dead": True})

    def send(self, m):
        with self.out:
            self.p.stdin.write((json.dumps(m, ensure_ascii=False) + "\n").encode("utf-8"))
            self.p.stdin.flush()

    def ask(self, m):
        f = Future()
        with self.lock:
            self.n += 1
            m["id"] = self.n
            self.fut[self.n] = f
        self.send(m)
        return f

    def tryit(self, i, text, hb=0, ms=0):
        return self.ask({"op": "try", "i": i, "text": text, "hb": hb, "ms": ms})

    def seg(self, i, j, text, hb=0):
        return self.ask({"op": "seg", "i": i, "j": j, "text": text, "hb": hb})

    def base(self, i, text, hb=0):
        self.send({"op": "base", "i": i, "text": text, "hb": hb})
        return self.q.get(timeout=1800)

    def tree(self, i):
        self.send({"op": "tree", "i": i})
        return self.q.get(timeout=600)["tree"]

    def close(self):
        self.p.kill()


def balanced(ts, i, j):
    """ts[i:j] has balanced brackets."""
    st = []
    for t in ts[i:j]:
        s = t[3]
        if s in OPEN:
            st.append(OPEN[s])
        elif s in CLOSE:
            if not st or st.pop() != s:
                return False
    return not st


def cut(text, a, b):
    """Remove text[a:b] and tidy the white space around it, keeping line structure."""
    left, right = text[:a], text[b:]
    if left.endswith((" ", "\n")) and right[:1] == " ":
        right = right[1:]
    if left.rstrip(" ").endswith("\n") and right[:1] == "\n":      # an empty line is left over
        left = left.rstrip(" ")
        right = right[1:]
    return left + right
