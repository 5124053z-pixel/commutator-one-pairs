"""g = s^2: the divisor scheme {chi = 0, C_{j0} = 0 (j=0..3)} at numeric base points."""
import sympy as sp
from fb import pair, bmatrix, charpoly, to_sympy

X, lam, z = sp.symbols('X lambda z')
P, Q = pair([0, 0, 1])
Bf = bmatrix(P, Q)
B = sp.Matrix([[to_sympy(Bf[i][j]) for j in range(4)] for i in range(4)])
chi = sp.expand(to_sympy(charpoly(Bf)))
M = X * sp.eye(4) - B
cof = [sp.numer(sp.together(sp.cancel(M.minor_submatrix(j, 0).det()))) for j in range(4)]
for z0 in (1, 2, sp.Rational(-3, 5)):
    eqs = [sp.expand(e.subs(z, z0)) for e in cof + [chi]]
    for order in ('lex',):
        G = sp.groebner(eqs, X, lam, order=order)
        print('z0 =', z0)
        for e in G.exprs:
            print('   ', sp.factor(e))
