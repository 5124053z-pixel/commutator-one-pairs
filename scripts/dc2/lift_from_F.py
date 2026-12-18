"""Lift conditions read off from the phase F = lam (Z - mu) - w^2 Z + S(w, lam),  S = 2 int_0^w g(lam - tau^2) dtau.
Two configurations: fold (Z, w) = (0, w0) and regular (z0, v), both at lam = p0, mu = q0.
 (q)  F_lam = 0 at both:    q0 = 2 int_0^w0 g'(p0 - tau^2) = z0 + 2 int_0^v g'(p0 - tau^2)
 (p)  F_w = 0 at (z0, v):   g(p0 - v^2) = v z0,  with p0 = w0^2  (fold: xi = 0)
 (area) F - Theta equal at both:  int_0^z0 theta dZ = (p0 - v^2) z0 + 2 int_w0^v g(p0 - tau^2) dtau
Compared with the data of the five examples verified by gen.py."""
import sympy as sp
s, tau, Z = sp.symbols('s tau Z'); R = sp.Rational
ex = [  # v, w0, g, z0, q0, theta
 (2, 1, s + R(3,5)*s**2, R(6,5), R(18,5), -R(608125,31104)*Z**4 + R(32825,648)*Z**3 - R(30715,864)*Z**2 + Z),
 (3, R(1,2), s + R(4,15)*s**2, R(35,9), R(49,45), -R(5388039,13445600)*Z**4 + R(162567,48020)*Z**3 - R(428733,54880)*Z**2 + Z/2),
 (1, 0, s + 3*s**2, 2, 0, -R(33,64)*Z**4 + R(9,4)*Z**3 - R(43,16)*Z**2),
 (2, 1, s + s**2 + R(10,51)*s**3, R(6,17), R(90,17), -R(563555491,435456)*Z**4 + R(10140143,9072)*Z**3 - R(3147397,12096)*Z**2 + Z),
 (2, 0, s + s**2 + R(5,48)*s**3, R(8,3), 0, -R(8181,14336)*Z**4 + R(729,224)*Z**3 - R(1161,224)*Z**2)]
for v, w0, g, z0, q0, th in ex:
    p0 = sp.Integer(w0)**2 if isinstance(w0, int) else w0**2
    gp = sp.diff(g, s)
    I = lambda e, a, b: sp.integrate(e.subs(s, p0 - tau**2), (tau, a, b))
    cq = (sp.simplify(q0 - 2*I(gp, 0, w0)) == 0, sp.simplify(q0 - z0 - 2*I(gp, 0, v)) == 0)
    cp = sp.simplify(g.subs(s, p0 - v**2) - v*z0) == 0
    ca = sp.simplify(sp.integrate(th, (Z, 0, z0)) - ((p0 - v**2)*z0 + 2*I(g, w0, v))) == 0
    print('g = %-32s (q): %s  (p): %s  (area): %s' % (g, cq, cp, ca))
