# Graded pseudo-differential arithmetic in D(G_m): elements dict k -> {e: coeff} (th-exponent e may be < 0).
# f(th) X^j = X^j f(th+j); (th+j)^e expanded in th^{-1} for e<0. Truncate exponents < -T.
from fractions import Fraction as F
T = 40
def gbinom(e, s):
    r = F(1)
    for i in range(s): r = r * (e - i) / (i + 1)
    return r
def shift(f, j):
    if j == 0: return dict(f)
    r = {}
    for e, c in f.items():
        s = 0
        while e - s >= -T:
            b = gbinom(e, s)
            if b == 0 and e >= 0 and s > e: break
            if b: r[e-s] = r.get(e-s, 0) + c * b * F(j)**s
            s += 1
    return {e: c for e, c in r.items() if c}
def smul(f, g):
    r = {}
    for e1, c1 in f.items():
        for e2, c2 in g.items():
            if e1 + e2 >= -T: r[e1+e2] = r.get(e1+e2, 0) + c1*c2
    return {e: c for e, c in r.items() if c}
def mul(A, B):
    R = {}
    for i, f in A.items():
        for j, g in B.items():
            h = smul(shift(f, j), g)
            if h:
                d = R.setdefault(i+j, {})
                for e, c in h.items(): d[e] = d.get(e, 0) + c
    return {k: {e: c for e, c in v.items() if c} for k, v in R.items() if any(v.values())}
def add(A, B, s=1):
    R = {k: dict(v) for k, v in A.items()}
    for k, v in B.items():
        d = R.setdefault(k, {})
        for e, c in v.items(): d[e] = d.get(e, 0) + s*c
    return {k: {e: c for e, c in v.items() if c} for k, v in R.items() if any(v.values())}
def plus(A): return {k: {e: c for e, c in v.items() if e >= 0} for k, v in A.items() if any(e >= 0 and c for e, c in v.items())}
def sqrt(P, w, u, beta, imax):
    # S = sum_i X^{w-u i} s_i, s_0 = beta; solve S*S = P component by component
    S = {w: dict(beta)}
    for i in range(1, imax+1):
        k = 2*w - u*i
        known = mul(S, S).get(k, {})
        rhs = add({0: P.get(k, {})}, {0: known}, -1).get(0, {})
        # solve beta(th + w - u i) s(th) + s(th + w) beta(th) = rhs, top-down in exponents
        bsh = shift(beta, w - u*i); d = max(beta)
        s = {}
        top = max(rhs) - d if rhs else None
        if top is None: continue
        resid = dict(rhs)
        for e in range(top, -T - 1, -1):
            c = resid.get(e + d, 0)
            if c:
                c = c / 2
                s[e] = c
                t = add({0: smul(bsh, {e: c})}, {0: smul(shift({e: c}, w), beta)}).get(0, {})
                resid = add({0: resid}, {0: t}, -1).get(0, {})
        S[w - u*i] = s
    return S
