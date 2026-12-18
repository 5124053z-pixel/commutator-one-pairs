"""d = 4, g = s^4 + a3 s^3 + a1 s: top hbar term of the correction (prediction: -(96/(5*7^8)) g'''(lambda) hbar^6)."""
import time
import sympy as sp
from fh import pair, bmatrix, charpoly, to_sympy, comm_is_one
A1, A3, lam, hb = sp.symbols('a1 a3 lambda hbar')
t0 = time.time()
P, Q = pair([0, A1, 0, A3, 1])
assert comm_is_one(P, Q)
chi = sp.Poly(sp.expand(to_sympy(charpoly(bmatrix(P, Q)))), hb)
print('hbar powers present:', sorted(k for (k,) in chi.as_dict()))
top = chi.coeff_monomial(hb**6)
g3 = 24 * lam + 6 * A3
print('hbar^6:', sp.factor(top), '  ratio to g\'\'\':', sp.cancel(top / g3), ' predicted', -sp.Rational(96, 5 * 7**8))
print('time %.1f' % (time.time() - t0))
