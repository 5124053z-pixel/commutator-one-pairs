"""g = s^2: divisor ideal for symbolic z0.  Claim: (chi, C_00..C_30) = I over Q(z), where
I = ( lam(4 z lam + 1), (3X + z)(4 z lam + 1), (3X + z)^2 - 4 lam / z^2 )."""
import sympy as sp
from fb import pair, bmatrix, charpoly, to_sympy

X, lam, z = sp.symbols('X lambda z')
P, Q = pair([0, 0, 1])
Bf = bmatrix(P, Q)
B = sp.Matrix([[to_sympy(Bf[i][j]) for j in range(4)] for i in range(4)])
chi = sp.expand(to_sympy(charpoly(Bf)))
M = X * sp.eye(4) - B
cof = [sp.numer(sp.together(sp.cancel(M.minor_submatrix(j, 0).det()))) for j in range(4)]
dom = sp.QQ.frac_field(z)
I = [lam * (4 * z * lam + 1), (3 * X + z) * (4 * z * lam + 1), z**2 * (3 * X + z)**2 - 4 * lam]
GI = sp.groebner(I, X, lam, order='lex', domain=dom)
print('gens of (chi, C_j0) reduce to 0 mod I:', [GI.reduce(sp.expand(e))[1] == 0 for e in cof + [chi]])
GJ = sp.groebner([sp.expand(e) for e in cof + [chi]], X, lam, order='lex', domain=dom)
print('gens of I reduce to 0 mod (chi, C_j0):', [GJ.reduce(sp.expand(e))[1] == 0 for e in I])
print('Groebner basis of (chi, C_j0):', [sp.factor(e) for e in GJ.exprs])
