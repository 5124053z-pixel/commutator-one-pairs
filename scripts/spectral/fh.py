"""python-flint version of bmat.py, with hbar: [d, z] = hb, P = W^2 + d + hb/(2z), [P,Q] = hb.

Coefficient ring: Q[z, w, a0, a1, a2, b, lam, X] with z*w = 1 and a2*b = 1 (normalised
monomial-wise).  Operators are dicts {order: coeff}.  quantum=False gives the commutative
(Poisson/classical) analogue, where d is a commuting symbol xi.
"""
import sympy as sp
import flint

NAMES = ('z', 'w', 'a0', 'a1', 'a2', 'b', 'lam', 'X', 'a3', 'hb')
ctx = flint.fmpq_mpoly_ctx.get(NAMES, 'lex')
z, w, a0, a1, a2, b, lam, X, a3, hb = ctx.gens()
ZERO = ctx.from_dict({})
ONE = ZERO + 1
PAIRS = ((0, 1), (4, 5))


def nz(p):
    out = {}
    for e, c in p.to_dict().items():
        e = list(e)
        for i, j in PAIRS:
            m = min(e[i], e[j])
            e[i] -= m
            e[j] -= m
        e = tuple(e)
        out[e] = out.get(e, 0) + c
    return ctx.from_dict({e: c for e, c in out.items() if c != 0})


def dz(p):
    return nz(hb * (p.derivative(0) - w * w * p.derivative(1)))


def clean(op):
    return {k: v for k, v in op.items() if v != 0}


def mul(A, B, quantum=True):
    out = {}
    for i, ai in A.items():
        for j, bj in B.items():
            d = bj
            binom = 1
            for k in range(i + 1 if quantum else 1):
                if d == 0:
                    break
                out[i - k + j] = out.get(i - k + j, ZERO) + binom * ai * d
                d = dz(d)
                binom = binom * (i - k) // (k + 1)
    return clean({k: nz(v) for k, v in out.items()})


def add(A, B, cb=1):
    out = dict(A)
    for k, v in B.items():
        out[k] = out.get(k, ZERO) + cb * v
    return clean(out)


def from_sympy(expr, syms):
    """sympy polynomial in the sympy symbols `syms` (dict name->flint gen) -> flint."""
    names = list(syms)
    P = sp.Poly(expr, *[sp.Symbol(n) for n in names])
    r = ZERO
    for mon, c in P.terms():
        t = ONE * flint.fmpq(int(sp.Rational(c).p), int(sp.Rational(c).q))
        for n, e in zip(names, mon):
            t = t * syms[n] ** e
        r = r + t
    return r


SYMS = {'a0': a0, 'a1': a1, 'a2': a2, 'a3': a3, 'lam': lam}


def pair(gcoeffs, quantum=True):
    """gcoeffs: sympy coefficients of g, low -> high, in symbols a0,a1,a2 or numbers."""
    s, L, t = sp.symbols('s lam t')
    d = len(gcoeffs) - 1
    g = sum(c * s**i for i, c in enumerate(gcoeffs))
    gop = clean({i: from_sympy(sp.sympify(c), SYMS) for i, c in enumerate(gcoeffs)})
    W = mul({0: w}, gop, quantum)
    P = add(mul(W, W, quantum), {1: ONE})
    if quantum:
        P = add(P, {0: hb * w * flint.fmpq(1, 2)})
    h = sp.expand(2 * sp.integrate(sp.diff(g, s).subs(s, L + t**2 * (s - L)), (t, 0, 1)))
    hp = sp.Poly(h, L)
    Q = {0: z}
    Pj = {0: ONE}
    for j in range(d):
        hj = sp.Poly(hp.coeff_monomial(L**j), s).all_coeffs()[::-1]
        hop = clean({i: from_sympy(c, SYMS) for i, c in enumerate(hj)})
        Q = add(Q, mul(mul(hop, W, quantum), Pj, quantum))
        if j < d - 1:
            Pj = mul(Pj, P, quantum)
    return P, Q


def bmatrix(P, Q, quantum=True):
    """lc(P) must be (unit)^2 * w^2 with unit in {1, a2}: its inverse is z^2 * b^2 or z^2."""
    p = max(P)
    lc = P[p]
    inv = None
    for cand in (z * z, z * z * b * b):
        if nz(lc * cand) == ONE:
            inv = cand
    assert inv is not None, lc
    maxord = max(Q) + p - 1
    dP = {}
    Pm = {0: ONE}
    m = 0
    while m * p <= maxord:
        for i in range(p):
            dP[(i, m)] = mul({i: ONE}, Pm, quantum)
        m += 1
        if m * p <= maxord:
            Pm = mul(Pm, P, quantum)
    B = [[ZERO] * p for _ in range(p)]
    for r in range(p):
        Xop = mul({r: ONE}, Q, quantum)
        while Xop:
            n = max(Xop)
            i, m = n % p, n // p
            c = nz(Xop[n] * inv**m)
            B[r][i] = B[r][i] + c * lam**m
            Xop = clean({k: nz(v) for k, v in add(Xop, {k: c * v for k, v in dP[(i, m)].items()}, -1).items()})
    return B


def det(M):
    n = len(M)
    memo = {}

    def minor(row, cols):
        if row == n:
            return ONE
        key = (row, cols)
        if key not in memo:
            r = ZERO
            sign = 1
            for c in cols:
                if M[row][c] != 0:
                    r = r + sign * M[row][c] * minor(row + 1, tuple(x for x in cols if x != c))
                sign = -sign
            memo[key] = nz(r)
        return memo[key]

    return minor(0, tuple(range(n)))


def charpoly(B):
    n = len(B)
    M = [[(X if i == j else ZERO) - B[i][j] for j in range(n)] for i in range(n)]
    return det(M)


def to_sympy(p):
    syms = sp.symbols('z w a0 a1 a2 b lambda X a3 hbar')
    r = sp.Integer(0)
    for e, c in p.to_dict().items():
        t = sp.Rational(int(c.p), int(c.q))
        for sy, k in zip(syms, e):
            t *= sy**k
        r += t
    return r.subs({syms[1]: 1 / syms[0], syms[5]: 1 / syms[4]})


def comm_is_one(P, Q):
    return add(mul(P, Q), mul(Q, P), -1) == {0: hb}
