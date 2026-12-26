"""align.py: tactic blocks that start in the middle of a line and go on below get a line of their own, so that no
column depends on the length of a name.  Only white space changes."""
import golf

OPEN1 = {'by', '=>', '{', 'with', 'do'}
AFTER = {'<;>', '|', 'try', 'repeat', 'all_goals', 'any_goals', "repeat'"}


def gaps(text, ts=None):
    """[white space before each token] after the change; comments stay where they are"""
    ts = ts or golf.ltoks(text); n = len(ts)
    g = [text[(ts[k - 1][1] if k else 0):ts[k][0]] for k in range(n)]
    first = [k == 0 or '\n' in g[k] for k in range(n)]; col = [0] * n; ls = 0
    lead = 0
    for k in range(n):
        if k == 0: col[0] = ts[0][0] - (text.rfind('\n', 0, ts[0][0]) + 1)
        elif first[k]: col[k] = len(g[k]) - g[k].rfind('\n') - 1
        else: col[k] = col[k - 1] + len(ts[k - 1][3]) + len(g[k])
    todo = True; start = 0
    while todo:
        todo = False
        for k in range(start, n):
            if first[k] or not k: continue
            p = ts[k - 1][3]
            if not (p in OPEN1 or p == '(' and k > 1 and ts[k - 2][3] in AFTER): continue
            hit = None                                   # a later line that begins in the same column, before one further left
            for j in range(k + 1, n):
                if first[j]:
                    if col[j] < col[k]: break
                    if col[j] == col[k]: hit = j; break
            if hit is None: continue
            l = k
            while not first[l]: l -= 1
            base = col[l]; q = l
            while ts[q][3] == '·' and q + 1 < k: q += 1; base = col[q]
            new = base + 2; d = new - col[k]
            if d >= 0 and '\n' not in g[k] and new > col[k]: new = col[k]; d = 0
            e = k + 1                                    # end of the block: the first line further left
            while e < n and not (first[e] and col[e] < col[k]): e += 1
            on = True                                    # tokens on the line of k move with it
            for j in range(k, e):
                if first[j] and j > k:
                    on = False; i = g[j].rfind('\n'); w = col[j] + d; g[j] = g[j][:i + 1] + ' ' * w
                    col[j] = w
                elif j == k: g[k] = '\n' + ' ' * new; first[k] = True; col[k] = new
                else: col[j] = col[j - 1] + len(ts[j - 1][3]) + len(g[j])
            start = k + 1; todo = True
            break
    return ts, g


def norm(text):
    ts, g = gaps(text)
    if not ts: return text
    return ''.join(a + t[3] for a, t in zip(g, ts)) + text[ts[-1][1]:]


def isname(s): return s[0].isalpha() or s[0] in '_«' or ord(s[0]) > 0x36f and s[0].isidentifier()


def realign(old, new):
    """new = old with names replaced and perhaps another header: take over the line structure of norm(old)"""
    ot, g = gaps(old); nt = golf.ltoks(new); m = 0
    while m < len(ot) and m < len(nt):
        a, b = ot[-m - 1][3], nt[-m - 1][3]
        if a != b and not (isname(a) and isname(b)): break
        m += 1
    if not m: return new
    k0 = len(nt) - m; o0 = len(ot) - m; out = [new[:nt[k0][1]]]
    for i in range(1, m): out.append(g[o0 + i]); out.append(nt[k0 + i][3])
    return ''.join(out) + new[nt[-1][1]:]


if __name__ == '__main__':
    import sys, os
    sys.stdout.reconfigure(encoding='utf-8')
    n = 0
    for f in golf.files():
        t = open(golf.PROOF + '/' + f, encoding='utf-8').read(); u = norm(t)
        a, b = golf.ltoks(t), golf.ltoks(u)
        assert [x[3] for x in a] == [x[3] for x in b], f
        assert golf.count(t) == golf.count(u), f
        assert norm(u) == u, f
        c = u.count('\n') - t.count('\n'); n += c
        if c: print(f, c, end='; ')
    print(n)
