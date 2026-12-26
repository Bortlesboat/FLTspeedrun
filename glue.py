"""glue.py: white space between two symbols that the counter reads as one symbol when they touch"""
import collections, re, sys
import golf


def glue(text, skip=(), nl=True):
    """(new text, [(offset in the new text, pair)]); skip = numbers of the places to leave alone"""
    ts = golf.toks(text); out = []; e = 0; places = []; n = 0; size = 0; k = 0
    while k < len(ts) - 1:
        a, b, c, s = ts[k]; a2, b2, c2, s2 = ts[k + 1]
        gap = text[b:a2]
        if gap and not gap.strip() and (nl or '\n' not in gap) and not (s[-1].isalnum() or s[-1] in "_'»›.\"!?" or s2[0] in '."'):
            lo = max(0, k - 2); hi = min(len(ts), k + 4); w0 = text[ts[lo][0]:ts[hi - 1][1]]
            i = b - ts[lo][0]; w1 = w0[:i] + w0[i + len(gap):]
            try: d = golf.count(w0) - golf.count(w1)
            except Exception: d = 0
            if d > 0:
                if n not in skip:
                    x = text[e:b]; out.append(x); size += len(x); e = a2; places.append((size, s + s2, n, '\n' in gap))
                n += 1
        k += 1
    out.append(text[e:])
    return ''.join(out), places


if __name__ == '__main__':
    import os
    C = collections.Counter(); N = collections.Counter(); T = 0
    for f in golf.files():
        if f in golf.frozen(): continue
        q = 'best/' + f.replace('/', '.'); t = open(q if os.path.exists(q) else golf.PROOF + '/' + f, encoding='utf-8').read()
        u, p = glue(t); d = golf.count(t) - golf.count(u); T += d
        for x in p: C[x[1]] += 1; N[x[1]] += x[3]
        if d != len(p): print(f, 'places', len(p), 'saved', d)
    print(T, C.most_common(40)); print('with a line break', N.most_common(8))
