"""Check: B(lambda) equals the matrix of hbar d/dlambda + S_lambda on K[lambda][w]/(hbar d/dw + S_w)
in the basis (lambda - w^2)^r, r < 2d, where S = z lam - z w^2 + 2 int_0^w g(lam - x^2) dx."""
import sys
import sympy as sp
from fh import pair, bmatrix, to_sympy

w, x, z, lam, hb = sp.symbols('w x z lambda hbar')


def check(gc):
    d = len(gc) - 1
    g = lambda t: sum(c * t**i for i, c in enumerate(gc))
    S = z * lam - z * w**2 + 2 * sp.integrate(g(lam - x**2), (x, 0, w))
    Sw, Sl = sp.expand(sp.diff(S, w)), sp.expand(sp.diff(S, lam))
    lc = sp.Poly(Sw, w).LC()

    def red(f):
        f = sp.Poly(sp.expand(f), w)
        while f.degree() >= 2 * d:
            n = f.degree()
            c = sp.cancel(f.LC() / lc)
            m = w**(n - 2 * d)
            f = sp.Poly(sp.expand(f.as_expr() - c * (hb * sp.diff(m, w) + Sw * m)), w)
        return [sp.cancel(f.coeff_monomial(w**k)) for k in range(2 * d)]

    basis = [(lam - w**2)**r for r in range(2 * d)]
    M = sp.Matrix([red(b) for b in basis])
    N = sp.Matrix([red(hb * sp.diff(b, lam) + Sl * b) for b in basis])
    Bgm = (N * M.inv()).applyfunc(sp.cancel)
    P, Q = pair(gc)
    Bf = bmatrix(P, Q)
    B = sp.Matrix([[to_sympy(Bf[i][j]) for j in range(2 * d)] for i in range(2 * d)])
    return (Bgm - B).applyfunc(sp.cancel) == sp.zeros(2 * d, 2 * d)


A0, A1 = sp.symbols('a0 a1')
print('g = s^2:', check([0, 0, 1]))
print('g = s^2 + a1 s + a0:', check([A0, A1, 1]))
print('g = s + a0:', check([A0, 1]))
print('g = s^3:', check([0, 0, 0, 1]))
