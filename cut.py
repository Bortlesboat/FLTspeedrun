"""cut.py: the top-level commands of a text, and taking some of them out"""
import re
import golf
from model import DECL


def commands(text):
    """[(start, end, declared name or None)]: a command starts at a token in column 0"""
    ts = golf.ltoks(text); n = len(ts); st = []
    for k in range(n):
        a = ts[k][0]
        if a == 0 or text[a - 1] == '\n': st.append(k)
    # an attribute or `.. in` on a line of its own belongs to the command after it
    st = [k for i, k in enumerate(st) if not (i and (ts[st[i - 1]][3] == '@[' and all(ts[j][3] not in DECL and ts[j][3] != 'instance' for j in range(st[i - 1], k)) or ts[k - 1][3] == 'in'))]
    out = []
    for i, k in enumerate(st):
        e = st[i + 1] if i + 1 < len(st) else n; nm = None
        for j in range(k, min(e - 1, k + 40)):
            if ts[j][3] in DECL:
                s = ts[j + 1][3]
                if s not in (':', '(', '{', '[', ':='): nm = s.replace('_root_.', '').replace('«', '').replace('»', '')
                break
        out.append((ts[k][0], ts[e - 1][1], nm))
    return out


def without(text, names):
    """text without the declarations with these names; (new text, the ones that were found)"""
    names = {n.replace('«', '').replace('»', '') for n in names}; out = []; e = 0; hit = []
    for a, b, nm in commands(text):
        if nm in names and nm not in hit:
            out.append(text[e:a]); e = b; hit.append(nm)
            while e < len(text) and text[e] in ' ': e += 1
            if text[e:e + 1] == '\n': e += 1
    out.append(text[e:]); return ''.join(out), hit
