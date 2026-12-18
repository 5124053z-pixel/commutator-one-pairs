# Exact checks (Fractions) of every step of PROOF_FAMILY_ja.md for given d.
import sys
from fractions import Fraction as Fr
from math import comb
d = int(sys.argv[1]); n = 2*d-1; w = d+1; N = 2*d+2; h = Fr(d-1, 2)
# ---- polynomial helpers (coefficient lists, index = power) ----
def trim(p):
    while p and p[-1] == 0: p.pop()
    return p
def padd(a, b, s=1):
    m = max(len(a), len(b)); return trim([(a[i] if i < len(a) else 0) + s*(b[i] if i < len(b) else 0) for i in range(m)])
def pmul(a, b):
    if not a or not b: return []
    o = [Fr(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): o[i+j] += x*y
    return trim(o)
def pshift(a, s):  # a(th+s)
    o = [Fr(0)]*len(a)
    for i, x in enumerate(a):
        if x:
            for k in range(i+1): o[k] += x*comb(i, k)*Fr(s)**(i-k)
    return trim(o)
def pev(a, x):
    v = Fr(0)
    for c in reversed(a): v = v*x + c
    return v
beta = [Fr(1)]
for k in range(d): beta = pmul(beta, [k - h, Fr(1)])
lam = pmul(pshift(beta, w), beta)
r = [Fr(d, 2), Fr(-1)]
sig = lambda j: w*n - j*(2*d+1)
bdeg = lambda j: d*(n-2*j)+j
def T(f, s): return padd(pmul(pshift(lam, s), f), pmul(lam, pshift(f, N)), -1)
def U(f, s): return padd(pmul(pshift(r, s), f), pmul(r, pshift(f, 1)), -1)
def solveT(rho, s, deg):   # top-down: T raises degree by exactly 2d-1
    f = [Fr(0)]*(deg+1); res = rho[:]
    for e in range(deg, -1, -1):
        lead = 2*d*s - (2*d+2)*e
        assert lead != 0
        co = res[e+2*d-1] if e+2*d-1 < len(res) else Fr(0)
        f[e] = co/lead
        res = padd(res, T([Fr(0)]*e + [f[e]], s), -1)
    return trim(f), res   # res must be 0 for a polynomial solution
ok = True
pi = [Fr(1)] 
for k in range(n): pi = pmul(pi, pshift(beta, k*w))
pis = [pi]
Zl = [h - k for k in range(2*d+1) if k != d]
for j in range(1, d+1):
    s, s0, b = sig(j), sig(j-1), bdeg(j)
    rho = [-x for x in U(pis[-1], s0)]
    c = d + 1 - s; p = (-1)**b; q = -p
    # (P) parity of rho wrt theta -> c-N-theta
    refl = pshift([x*(-1)**i for i, x in enumerate(rho)], -(c - N))   # rho(c-N-th) = rho(-(th) + c-N)
    par_ok = padd(refl, [q*x for x in rho], -1) == []
    # chains
    chains = []
    for k1 in range(2*d+1):
        if k1 == d: continue
        t = h - k1 - s
        for k2 in range(2*d+1):
            if k2 == d: continue
            sx = h - k2
            if (sx - t) % N == 0 and sx >= t: chains.append((k1, k2, t, int((sx - t)/N)))
    pred_len = sorted([d-j]*(d+j-2) + [d-1-j]*(d-j if j <= d-1 else 0))
    len_ok = sorted(m for *_, m in chains) == pred_len
    def weights(t, m):
        wts = []
        for i in range(m+1):
            a = Fr(1)
            for l in range(i): a *= pev(lam, t + l*N)
            for l in range(i+1, m+1): a *= pev(lam, t + s + l*N)
            wts.append((t + i*N, a))
        return wts
    chainvals = [sum(wv*pev(rho, x) for x, wv in weights(t, m)) for (_, _, t, m) in chains]
    nz_w = all(wv != 0 for (_, _, t, m) in chains for _, wv in weights(t, m))
    # self-mirror chains: w_0 = w_m
    selfm = [(k1, k2) for (k1, k2, t, m) in chains if k1 + k2 == 2*d]
    sym_ok = all(weights(t, m)[0][1] == weights(t, m)[-1][1] for (k1, k2, t, m) in chains if k1 + k2 == 2*d)
    # (C) completeness on class, with large E (E = b + 2*(something))
    E = b + 2*(2*d + 4)
    cen = Fr(c - N, 2)
    tgt = [k for k in range(E + 2*d) if (-1)**k == q]
    def mono(k): return pshift([Fr(0)]*k + [Fr(1)], -cen)  # (th - cen)^k
    rows = [[sum(wv*pev(mono(k), x) for x, wv in weights(t, m)) for k in tgt] for (_, _, t, m) in chains]
    def rank(M):
        M = [row[:] for row in M]; rk = 0; cols = len(M[0]) if M else 0
        for col in range(cols):
            piv = next((i for i in range(rk, len(M)) if M[i][col] != 0), None)
            if piv is None: continue
            M[rk], M[piv] = M[piv], M[rk]
            for i in range(len(M)):
                if i != rk and M[i][col] != 0:
                    fct = M[i][col]/M[rk][col]; M[i] = [a - fct*bb for a, bb in zip(M[i], M[rk])]
            rk += 1
        return rk
    codim = d if b % 2 else d - 1
    rk = rank(rows)
    # solve
    pj, res = solveT(rho, s, b)
    poly_ok = res == []
    pis.append(pj)
    # parity of pi_j wrt th -> c - th, sign p
    reflp = pshift([x*(-1)**i for i, x in enumerate(pj)], -c)
    ppar_ok = padd(reflp, [p*x for x in pj], -1) == []
    good = par_ok and len_ok and all(v == 0 for v in chainvals) and nz_w and sym_ok and rk == codim and poly_ok and ppar_ok
    ok &= good
    print('d=%d j=%d sigma=%d b=%d | rho parity %s | chains %d (lengths ok %s, self-mirror %d, w0=wm %s, weights!=0 %s) | chain values all 0: %s | rank on class %d = codim %d | poly solution %s | pi parity %s'
          % (d, j, s, b, par_ok, len(chains), len_ok, len(selfm), sym_ok, nz_w, all(v == 0 for v in chainvals), rk, codim, poly_ok, ppar_ok))
kappa = Fr(1)
for i in range(d): kappa *= Fr(-1, 2) - i
kappa /= Fr(__import__('math').factorial(d))
print('d=%d Pi_d = %s, C(-1/2,d) = %s, equal: %s' % (d, pis[-1], kappa, pis[-1] == [kappa]))
print('ALL OK' if ok and pis[-1] == [kappa] else 'FAIL')
