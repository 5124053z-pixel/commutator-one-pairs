"""Quantum correction chi - chi_cl, sorted by powers of hbar, for d = 1..4."""
import sys, time
import sympy as sp
from fh import pair, bmatrix, charpoly, to_sympy, comm_is_one

A0, A1, A2, A3 = sp.symbols('a0 a1 a2 a3')
Xs, ls, zs, hb = sp.symbols('X lambda z hbar')

def corr(gc, tag):
    t0 = time.time()
    P, Q = pair(gc)
    assert comm_is_one(P, Q)
    chi = sp.expand(to_sympy(charpoly(bmatrix(P, Q))))
    c = sp.Poly(chi, hb)
    print(tag, ' (%.2fs)' % (time.time() - t0))
    for (k,), co in sorted(c.as_dict().items()):
        if k:
            print('   hbar^%d: %s' % (k, sp.factor(co)))
    return chi

corr([A0, A1], 'd=1 general (a2 unused: lc must be 1 or a2) -- monic')  if False else None
corr([A0, 1], 'd=1: g = s + a0')
corr([A0, A1, A2], 'd=2: general')
corr([0, 0, 0, 1], 'd=3: s^3')
corr([A0, A1, A2, 1], 'd=3: monic general')
corr([0, 0, 0, 0, 1], 'd=4: s^4')
