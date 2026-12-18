# Classical (Poisson) analogue of the family, and the example of
# Guccione-Guccione-Valqui, arXiv:1401.1784, Remark 2.7.
# Bracket: {a,b} = a_xi b_z - a_z b_xi, so {xi,z} = 1.
from sympy import symbols, Rational, binomial, diff, simplify, expand, integrate, cancel, fraction, degree, together

xi, z, p, w, x, y = symbols('xi z p w x y')

def br(a, b, u=xi, v=z):
    return simplify(diff(a, u)*diff(b, v) - diff(a, v)*diff(b, u))

ok = True

# (1) g = xi^d: q = sum_{j<=d} binom(d-1/2, j) xi^j w^(2d-1-2j), w = xi^d/z.
for d in range(1, 7):
    W = xi**d/z
    P = xi + W**2
    Q = sum(binomial(Rational(2*d-1, 2), j)*xi**j*W**(2*d-1-2*j) for j in range(d+1))
    Q = cancel(together(Q))
    den = fraction(Q)[1]
    c = br(P, Q)
    good = (c == binomial(2*d, d)/Rational(4)**d) and den.free_symbols <= {z}
    ok &= bool(good)
    print('d=%d  {p,q}=%s  denominator=%s  %s' % (d, c, den, 'OK' if good else 'FAIL'))

# (2) arbitrary polynomial g: q = -int g(p-w^2) w^-2 dw at w = g/z.
def mate(g):
    P = xi + (g/z)**2
    Q = integrate(expand(-g.subs(xi, p - w**2)/w**2), w)
    return P, cancel(together(Q.subs(p, P).subs(w, g/z)))

for g in [xi**2, xi**3 - 2*xi + 7, 3*xi**2 - Rational(1, 12), xi**4 + xi]:
    P, Q = mate(g)
    num, den = fraction(Q)
    good = (br(P, Q) == 1) and den.free_symbols <= {z}
    ok &= bool(good)
    print('g=%s  {p,q}=%s  deg_xi(p,q)=(%d,%d)  %s' % (g, br(P, Q), degree(P*z**2, xi), degree(num, xi), 'OK' if good else 'FAIL'))

# (3) GGV Remark 2.7 is the case g = 3 xi^2 - 1/12 with xi = x^2 y + 1/6, z = 1/x.
PG = 1/x + x**3*y*(2 + 18*x**2*y + 36*x**4*y**2) + x**9*y**3*(8 + 72*x**2*y + 216*x**4*y**2 + 216*x**6*y**3)
QG = x**2*y + x**6*y**2*(1 + 6*x**2*y + 9*x**4*y**2)
P, Q = mate(3*xi**2 - Rational(1, 12))
sub = {xi: x**2*y + Rational(1, 6), z: 1/x}
good = (br(PG, QG, x, y) == -1 and simplify(QG - (P.subs(sub) - Rational(1, 6))) == 0
        and simplify(PG - Q.subs(sub)) == 0 and br(sub[xi], sub[z], x, y) == 1)
ok &= bool(good)
print('GGV Remark 2.7: [P,Q]=%s, Q_GGV = p - 1/6, P_GGV = q : %s' % (br(PG, QG, x, y), 'OK' if good else 'FAIL'))
print('ALL OK' if ok else 'SOME FAILED')
