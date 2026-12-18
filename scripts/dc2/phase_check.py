"""Phase function F = lam (Z - mu) - w^k Z + k int_0^w tau^(k-2) g(lam - tau^k) dtau.
Twisted differential: T_w(U) = dU/dw + U F_w,  T_lam(U) = dU/dlam + U F_lam  (so that T(U) e^F is exact).
Checks, as polynomial identities, that the relations of the exact-WKB module hold for the classes  e_m = [w^(m-1)],
e_0 = [w^(k-1)]  (s = lam - w^k acts as d/dZ, z as Z, lam as -d/dmu, d/dlam of the module as mu):
  (R0)  Z w^(k-1) - g(s) w^(k-2)                    = T_w(-1/k)                       [z e_0 = g e_{k-1}]
  (Rm)  w^k Z w^(m-1) - g(s) w^k w^(m-2) - (m/k) w^(m-1) = T_w(-w^m/k), m = 2..k-1  [(lam-s) z e_m = ...]
  (R1)  w^k Z - g(s) w^(k-1) - (1/k)          = T_w(-w/k)                       [(lam-s) z e_1 = g e_0 - ((k-1)/k) e_1]
  (Q)   mu - Z - H(lam, s) w^(k-1)            = -T_lam(1)                       [d/dlam = z + H Sigma]"""
import sympy as sp, sys
w, lam, Z, mu, tau, t = sp.symbols('w lam Z mu tau t')
def run(k, g):
    s = lam - w**k
    F = lam*(Z - mu) - w**k*Z + k*sp.integrate(tau**(k - 2)*g(lam - tau**k), (tau, 0, w))
    Tw = lambda U: sp.diff(U, w) + U*sp.diff(F, w)
    Tl = lambda U: sp.diff(U, lam) + U*sp.diff(F, lam)
    ok = [sp.expand(Z*w**(k - 1) - g(s)*w**(k - 2) - Tw(-sp.Rational(1, k))) == 0]
    for m in range(2, k):
        ok.append(sp.expand(w**k*Z*w**(m - 1) - g(s)*w**k*w**(m - 2) - sp.Rational(m, k)*w**(m - 1) - Tw(-w**m/k)) == 0)
    ok.append(sp.expand(w**k*Z - g(s)*w**(k - 1) - sp.Rational(1, k) - Tw(-w/k)) == 0)
    x = sp.Symbol('x'); gp = sp.diff(g(x), x)
    H = k*sp.integrate(t**(k - 2)*gp.subs(x, lam*(1 - t**k) + t**k*s), (t, 0, 1))
    ok.append(sp.expand(mu - Z - H*w**(k - 1) + Tl(1)) == 0)
    print('k = %d  g = %s : %s' % (k, g(x), ok))
run(2, lambda x: x + 3*x**2)
run(2, lambda x: x - x**2/2 + 5*x**3 + 7)
run(3, lambda x: x + 2*x**2)
run(4, lambda x: 2*x + x**3)
run(5, lambda x: x**2 - x)
