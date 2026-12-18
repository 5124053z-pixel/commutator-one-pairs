"""d = 2 and d = 3 curves with python-flint: general quadratic, quantum correction, d = 3."""
import time
import sympy as sp
from fb import pair, bmatrix, charpoly, to_sympy, comm_is_one, nz

A0, A1, A2 = sp.symbols('a0 a1 a2')
Xs, ls, zs = sp.symbols('X lambda z')


def show(tag, e):
    e = sp.expand(e)
    print(tag)
    for (k,), c in sorted(sp.Poly(e, Xs).as_dict().items()):
        print('   X^%d: %s' % (k, sp.factor(c)))


def curves(gc):
    P, Q = pair(gc)
    assert comm_is_one(P, Q)
    chi = to_sympy(charpoly(bmatrix(P, Q)))
    Pc, Qc = pair(gc, quantum=False)
    cl = to_sympy(charpoly(bmatrix(Pc, Qc, quantum=False)))
    return sp.expand(chi), sp.expand(cl)


t0 = time.time()
chi, cl = curves([0, 0, 1])
show('g = s^2: chi', chi)
print(' chi - classical =', sp.factor(chi - cl))
print(' time', round(time.time() - t0, 2))

t0 = time.time()
chi, cl = curves([A0, A1, A2])
show('g = a2 s^2 + a1 s + a0: chi', chi)
print(' chi - classical =', sp.factor(sp.expand(chi - cl)))
print(' time', round(time.time() - t0, 2))

t0 = time.time()
chi, cl = curves([0, 0, 0, 1])
show('g = s^3: chi', chi)
print(' chi - classical =', sp.factor(sp.expand(chi - cl)))
print(' time', round(time.time() - t0, 2))
