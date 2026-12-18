"""General k: (k-1)x(k-1) matrices Pi, Q over A = K[z, 1/z]<d> ([d,z] = 1) with Pi Q - Q Pi = 1 (hand-derived, exact-WKB module).
W = z^-1 g(d);  eps_m = (W^(m-i) z^-1)_{i<=m}  (row vectors, m = 1..k-1);  al = W eps_{k-1};
be_0 = al, be_j = (j/k) z^-1 eps_j + W be_{j-1};
Pi row m = d 1_m - ((k-m)/k) eps_m + [m = 1] g W eps_{k-1};
Q  row 1 = z 1_1 + sum_i z H_i al Pi^i;   row m = z 1_m - g' eps_{m-1} + sum_i (z H_i be_{m-1} - g H_i be_{m-2}) Pi^i  (m >= 2);
H(lam, s) = k int_0^1 t^(k-2) g'(lam (1 - t^k) + t^k s) dt = sum_i H_i(s) lam^i.
usage: python kmat.py k c1 c2 ...   (g = c1 s + c2 s^2 + ...)"""
import sys, sympy as sp
from fractions import Fraction as Fr
from math import comb
def ff(i, r):
    v = 1
    for q in range(r): v *= (i - q)
    return v
def mul(A, B):
    out = {}
    for (i1, j1), c1 in A.items():
        for (i2, j2), c2 in B.items():
            for r in range(j1 + 1):
                f = comb(j1, r)*ff(i2, r)
                if f == 0: continue
                k = (i1 + i2 - r, j1 + j2 - r); out[k] = out.get(k, 0) + c1*c2*f
    return {k: v for k, v in out.items() if v != 0}
def add(*Xs):
    out = {}
    for X in Xs:
        for k, v in X.items(): out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v != 0}
sc = lambda A, c: {k: v*c for k, v in A.items()} if c != 0 else {}
ONE = {(0, 0): Fr(1)}; Z = {(1, 0): Fr(1)}; ZI = {(-1, 0): Fr(1)}; D = {(0, 1): Fr(1)}
s, lam, t = sp.symbols('s lam t')
def pol(e):
    return {(0, m[0]): Fr(int(c.p), int(c.q)) for m, c in sp.Poly(e, s).terms()} if e != 0 else {}
K = int(sys.argv[1]); n = K - 1
coef = [sp.Rational(x) for x in sys.argv[2:]] or [1]
gs = sum(c*s**(i + 1) for i, c in enumerate(coef))
g = pol(gs); gp = pol(sp.diff(gs, s)); W = mul(ZI, g)
Hs = sp.expand(K*sp.integrate(t**(K - 2)*sp.diff(gs, s).subs(s, lam*(1 - t**K) + t**K*s), (t, 0, 1)))
Hi = [pol(c) for c in sp.Poly(Hs, lam).all_coeffs()[::-1]]
rmul = lambda a, row: [mul(a, x) for x in row]                       # a * row
radd = lambda *rows: [add(*[r[j] for r in rows]) for j in range(n)]
rmat = lambda row, M: [add(*[mul(row[k], M[k][j]) for k in range(n)]) for j in range(n)]
unit = lambda m, a: [dict(a) if j == m - 1 else {} for j in range(n)]
Wp = [ONE]
for i in range(K): Wp.append(mul(Wp[-1], W))
eps = {m: [mul(Wp[m - i], ZI) if i <= m else {} for i in range(1, n + 1)] for m in range(1, n + 1)}
al = rmul(W, eps[n])
be = {0: al}
for j in range(1, n): be[j] = radd(rmul(sc(ZI, Fr(j, K)), eps[j]), rmul(W, be[j - 1]))
Pi = []
for m in range(1, n + 1):
    row = radd(unit(m, D), rmul({(0, 0): Fr(-(K - m), K)}, eps[m]))
    if m == 1: row = radd(row, rmul(mul(g, W), eps[n]))
    Pi.append(row)
Q = [unit(1, Z)] + [radd(unit(m, Z), rmul(sc(gp, -1), eps[m - 1])) for m in range(2, n + 1)]
cur = dict(be)
for H in Hi:
    zH = mul(Z, H); gH = sc(mul(g, H), -1)
    Q[0] = radd(Q[0], rmul(zH, cur[0]))
    for m in range(2, n + 1): Q[m - 1] = radd(Q[m - 1], rmul(zH, cur[m - 1]), rmul(gH, cur[m - 2]))
    cur = {j: rmat(r, Pi) for j, r in cur.items()}
PQ = [rmat(r, Q) for r in Pi]; QP = [rmat(r, Pi) for r in Q]
C = [[add(PQ[i][j], sc(QP[i][j], -1)) for j in range(n)] for i in range(n)]
ok = all(C[i][j] == (ONE if i == j else {}) for i in range(n) for j in range(n))
od = lambda X: max((j for (_, j) in X), default=-1)
print('k = %d  g = %s   [Pi,Q] = 1 : %s   orders of (1,1) entries: (%d, %d)' % (K, gs, ok, od(Pi[0][0]), od(Q[0][0])))
if n == 1: print('   Pi =', Pi[0][0])
