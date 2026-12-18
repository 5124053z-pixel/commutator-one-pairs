"""g = s^2: singular base points of the curve family and the divisor of the eigenvector."""
import sympy as sp
from fb import pair, bmatrix, charpoly, to_sympy, comm_is_one

X, lam, z, T = sp.symbols('X lambda z T')
P, Q = pair([0, 0, 1])
Bf = bmatrix(P, Q)
B = sp.Matrix([[to_sympy(Bf[i][j]) for j in range(4)] for i in range(4)])
chi = sp.expand(to_sympy(charpoly(Bf)))

# closed form
Zv = X**2 - sp.Rational(64, 9) * lam**3
closed = (Zv - z**2 / 3)**2 - sp.Rational(8, 27) * z**3 * X - sp.Rational(16, 81) * lam - sp.Rational(4, 27) * z**4
print('closed form ok:', sp.expand(chi - closed) == 0)

# singular points: chi = chi_X = chi_lam = 0; eliminate X then lambda
r1 = sp.resultant(chi, sp.diff(chi, X), X)
r2 = sp.resultant(sp.diff(chi, lam), sp.diff(chi, X), X)
print('Res_lambda(Res_X(chi,chi_X), Res_X(chi_lam,chi_X)) =', sp.factor(sp.resultant(r1, r2, lam)))

# divisor: first component of the eigenvector = cofactors C_{j,0}
M = X * sp.eye(4) - B
cof = [sp.factor(sp.cancel(M.minor_submatrix(j, 0).det())) for j in range(4)]
res = []
for j, c in enumerate(cof):
    num = sp.numer(sp.together(c))
    r = sp.factor(sp.resultant(num, chi, X))
    print('C_%d0 : Res_X with chi =' % j, r)
    res.append(sp.numer(sp.together(r)))
g = res[0]
for r in res[1:]:
    g = sp.gcd(g, r)
print('gcd over j:', sp.factor(g))
