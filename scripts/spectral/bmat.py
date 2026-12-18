"""Connection matrix B(lambda) of a string pair and its characteristic curve.

Claim being checked (derived by hand, see SPECTRAL_ja.md):
  write  d^r Q = sum_{i<p} sum_m  c_{r,i,m}(z) d^i P^m   (left coefficients, right K[P]);
  B_{r,i}(lambda) = sum_m c_{r,i,m} lambda^m.  Then Zheglov's spectral curve at the base
  point z0 is det(X - B(lambda))|_{z=z0} = 0.

Test: for the (4,6) pair, z0 = 1, the curve found earlier by series methods
  f = -64X^4+128X^2Y^3-64Y^6+6X^2-6Y^3+X+Y/9+3/64   (x-form pair, x0 = 1).
"""
import sympy as sp

z, lam, X = sp.symbols('z lambda X')


def norm(op):
    op = {k: sp.cancel(v) for k, v in op.items()}
    return {k: v for k, v in op.items() if v != 0}


def mul(a, b):
    """(sum a_i d^i)(sum b_j d^j) with Leibniz rule."""
    out = {}
    for i, ai in a.items():
        for j, bj in b.items():
            d = bj
            for k in range(i + 1):
                if d == 0:
                    break
                out[i - k + j] = out.get(i - k + j, 0) + sp.binomial(i, k) * ai * d
                d = sp.diff(d, z)
    return norm(out)


def add(a, b, cb=1):
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, 0) + cb * v
    return norm(out)


def poly_op(coeffs):
    """polynomial in d with constant coefficients: list low->high."""
    return norm({i: sp.sympify(c) for i, c in enumerate(coeffs)})


def pair(g):
    """P, Q of the paper for a polynomial g(s) (sympy expr in s)."""
    s = sp.Symbol('s')
    t = sp.Symbol('t')
    gp = sp.Poly(g, s)
    d = gp.degree()
    gop = poly_op(gp.all_coeffs()[::-1])
    W = mul({0: 1 / z}, gop)
    P = add(add(mul(W, W), {1: sp.Integer(1)}), {0: 1 / (2 * z)})
    h = sp.expand(2 * sp.integrate(sp.diff(g, s).subs(s, lam + t**2 * (s - lam)), (t, 0, 1)))
    hp = sp.Poly(h, lam)
    Q = {0: z}
    Pj = {0: sp.Integer(1)}
    for j in range(d):
        hj = sp.Poly(hp.coeff_monomial(lam**j), s)
        hop = poly_op(hj.all_coeffs()[::-1])
        Q = add(Q, mul(mul(hop, W), Pj))
        Pj = mul(Pj, P)
    return P, Q


def order(op):
    return max(op) if op else -1


def bmatrix(P, Q):
    p = order(P)
    lc = P[p]
    dP = {}  # (i,m) -> d^i P^m
    Pm = {0: sp.Integer(1)}
    m = 0
    maxord = order(Q) + p - 1
    while m * p <= maxord:
        for i in range(p):
            dP[(i, m)] = mul({i: sp.Integer(1)}, Pm)
        Pm = mul(Pm, P)
        m += 1
    B = sp.zeros(p, p)
    for r in range(p):
        Xop = mul({r: sp.Integer(1)}, Q)
        while Xop:
            n = order(Xop)
            i, m = n % p, n // p
            c = sp.cancel(Xop[n] / lc**m)
            B[r, i] += c * lam**m
            Xop = add(Xop, {k: c * v for k, v in dP[(i, m)].items()}, -1)
    return B.applyfunc(sp.factor)


if __name__ == '__main__':
    s = sp.Symbol('s')
    P, Q = pair(s**2)
    comm = add(mul(P, Q), mul(Q, P), -1)
    print('[P,Q] =', comm)
    B = bmatrix(P, Q)
    sp.pprint(B)
    chi = sp.factor((X * sp.eye(4) - B).det())
    print('chi =', sp.collect(sp.expand(chi), X))

    # comparison with the x-form pair at x0 = 1:  g = a s^2 with a^2 = 8/27,
    # P_x ~ (2/3) P_g,  Q_x ~ (3/8) Q_g  (mod K[P]),  z0 = 1.
    a2 = sp.Rational(8, 27)
    # P and Q depend on a only through a^2: build them directly
    W0 = mul({0: 1 / z}, {2: sp.Integer(1)})
    Pg = add(add({k: a2 * v for k, v in mul(W0, W0).items()}, {1: sp.Integer(1)}), {0: 1 / (2 * z)})
    Qg = add({0: z}, {k: a2 * v for k, v in add(
        mul({1: sp.Rational(4, 3)}, W0), mul({0: sp.Rational(8, 3)}, mul(W0, Pg))).items()})
    print('[Pg,Qg] =', add(mul(Pg, Qg), mul(Qg, Pg), -1))
    Bg = bmatrix(Pg, Qg).subs(z, 1)
    Xx, Y = sp.symbols('Xx Y')
    chig = sp.expand((X * sp.eye(4) - Bg).det())
    # X_x = (3/8) X,  Y = (2/3) lambda
    chix = sp.expand(chig.subs({X: sp.Rational(8, 3) * Xx, lam: sp.Rational(3, 2) * Y}))
    f = -64*Xx**4 + 128*Xx**2*Y**3 - 64*Y**6 + 6*Xx**2 - 6*Y**3 + Xx + Y/9 + sp.Rational(3, 64)
    print('chi_x =', sp.collect(chix, Xx))
    ratio = sp.cancel(chix / f)
    print('chi_x / f =', ratio)
