"""simplib.py: simp calls in the tokens of a command, and changing their lists"""
import golf
LISTS = {'simp', 'simp_all', 'simpa', 'norm_num', 'dsimp'}; BYS = {'By.simp', 'By.simp_all', 'By.simpa', 'By.norm_num'}
def looks(x): return ('.' in x or '_' in x or x[0].isupper() or x[0] == '«' or len(x) > 4) and x not in ('this', '*') and x[0] not in '←-*('
def calls(ws):
    """[(index of the word, index of '[' or None, index of ']' or None, [(i, j) of the items])] of the simp calls without `only`"""
    r = []; i = 0
    while i < len(ws):
        if ws[i] in LISTS and (i == 0 or ws[i - 1] not in ('[', 'local', '@[', ',')):
            j = i + 1
            while j + 1 < len(ws) and ws[j] in ('+', '-') and ws[j + 1].isalpha(): j += 2
            if j < len(ws) and ws[j] == 'only': i = j; continue
            if j < len(ws) and ws[j] == '[':
                k = j + 1; dd = 1; it = [[k, k]]
                while k < len(ws) and dd:
                    dd += (ws[k] in golf.OPEN) - (ws[k] in golf.CLOSE)
                    if dd == 1 and ws[k] == ',': it.append([k + 1, k + 1])
                    elif dd: it[-1][1] = k + 1
                    k += 1
                r.append((i, j, k - 1, [tuple(x) for x in it if x[1] > x[0]])); i = k; continue
            r.append((i, None, None, []))
        elif ws[i] in BYS: r.append((i, None, None, []))
        i += 1
    return r
def change(t, drop=(), add=(), which=None):
    """text t: the names `drop` leave all simp lists, the names `add` go into the lists of the calls `which` (numbers; None: all)"""
    ts = golf.ltoks(t); ws = [x[3] for x in ts]; ed = []
    for n, (i, j, e, it) in enumerate(calls(ws)):
        ad = [x for x in add] if which is None or n in which else []
        if j is None:
            if not ad: continue
            s = ws[i]
            if s in BYS:
                nx = ws[i + 1] if i + 1 < len(ws) else None; pv = ws[i - 1] if i else None
                bare = (nx is None or nx in golf.CLOSE or nx == ',') and pv in (':=', '<|', '(', ',', '⟨', '=>', '[')
                x = 'by ' + s[3:] + ' [' + ', '.join(ad) + ']'; ed.append((ts[i][0], ts[i][1], x if bare else '(' + x + ')'))
            else: ed.append((ts[i][1], ts[i][1], ' [' + ', '.join(ad) + ']'))
            continue
        keep = [(a, b) for a, b in it if not (b - a == 1 and ws[a] in drop)]
        ad = [x for x in ad if x not in [ws[a] for a, b in keep if b - a == 1]]
        if len(keep) == len(it) and not ad: continue
        items = [t[ts[a][0]:ts[b - 1][1]] for a, b in keep] + ad
        if items: ed.append((ts[j][0], ts[e][1], '[' + ', '.join(items) + ']')); continue
        a, b = ts[j][0], ts[e][1]
        while a and t[a - 1] == ' ': a -= 1
        z = ws[e + 1] if e + 1 < len(ws) else None
        if i and ws[i - 1] == 'by' and 'By.' + ws[i] in BYS and j == i + 1 and (z is None or z in golf.CLOSE or z == ','): ed.append((ts[i - 1][0], b, 'By.' + ws[i]))
        else: ed.append((a, b, ''))
    for a, b, s in reversed(ed): t = t[:a] + s + t[b:]
    return t
