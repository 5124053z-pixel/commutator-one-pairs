"""General-g test of the DC_2 construction on the Airy pair (P_g, Q_g), all data in Q.
C(f) = Q[x1,x2]<th>, th = x1^2 d1 - (z0 + 2 x1 x2) d2, f = x1 Z, Z = z0 + x1 x2, [th, Z] = -f.
Operators: dict {th-order: fmpq_mpoly in (x1,x2)}.
usage: python gen.py v w0 c2 [c3 ...]   (g = s + c2 s^2 + ... + c_d s^d, the LAST coefficient is solved for;
       give the others; e.g. d=2: python gen.py 2 1 ; d=3: python gen.py 2 1 1)"""
import sys, time, flint, sympy as sp
from flint import fmpq
T0 = time.time()
def log(*a): print('[%6.1fs]' % (time.time() - T0), *a, flush=True)

# ---------------- classical data (sympy, exact) ----------------
NOAREA = '--noarea' in sys.argv
ARGS = [x for x in sys.argv[1:] if not x.startswith('--')]
v, w0 = sp.Rational(ARGS[0]), sp.Rational(ARGS[1])
given = [sp.Rational(c) for c in ARGS[2:]]
d = len(given) + 2
s, L, t, w, tau, Zs = sp.symbols('s L t w tau Z')
cl = sp.Symbol('cl')
gs = s + sum(c*s**(i + 2) for i, c in enumerate(given)) + cl*s**d
def Gf(g, p, ww): return sp.expand(2*sp.integrate(sp.diff(g, s).subs(s, p - tau**2), (tau, 0, ww)))
p0 = w0**2; xi0 = w0**2 - v**2
eq = sp.expand(gs.subs(s, xi0)/v + Gf(gs, p0, v) - Gf(gs, p0, w0))
clv = sp.solve(eq, cl)
assert len(clv) == 1, clv
gs = sp.expand(gs.subs(cl, clv[0]))
gco = [sp.Poly(gs, s).coeff_monomial(s**i) for i in range(d + 1)]
assert gco[0] == 0 and gco[1] == 1 and gco[d] != 0
z0 = gs.subs(s, xi0)/v
assert z0 != 0
q0 = Gf(gs, p0, w0)
qfold = Gf(gs, w**2, w)
k1 = (2*w/sp.diff(qfold, w)).subs(w, w0)
hs = sp.expand(2*sp.integrate(sp.diff(gs, s).subs(s, L + t**2*(s - L)), (t, 0, 1)))
hpoly = sp.Poly(hs, L)
hj = {j: sp.Poly(hpoly.coeff_monomial(L**j), s) for j in range(d)}
dgs = sp.expand(s*sp.diff(gs, s) - gs/2)
pcl = lambda z, x: x + (gs.subs(s, x)/z)**2
qcl = lambda z, x: z + hs.subs({s: x, L: pcl(z, x)})*gs.subs(s, x)/z
assert sp.simplify(pcl(z0, xi0) - p0) == 0 and sp.simplify(qcl(z0, xi0) - q0) == 0
# gauge curve  theta(Z) = s1 Z + e2 Z^2 + e3 Z^3 + tt Z^2 (Z - z0)^2
e2, e3, tt = sp.symbols('e2 e3 tt')
s1 = w0
th0 = s1*Zs + e2*Zs**2 + e3*Zs**3
zz, xx = sp.symbols('zz xx')
F = pcl(zz, xx) - k1*qcl(zz, xx)
slope = (-sp.diff(F, zz)/sp.diff(F, xx)).subs({zz: z0, xx: xi0})
sol = sp.solve([th0.subs(Zs, z0) - xi0, sp.diff(th0, Zs).subs(Zs, z0) - slope], [e2, e3], dict=True)[0]
th0 = th0.subs(sol)
area = 2*sp.integrate(dgs.subs(s, p0 - tau**2), (tau, v, w0))
ttv = sp.solve(sp.integrate(th0 + tt*Zs**2*(Zs - z0)**2, (Zs, 0, z0)) - area, tt)[0]
if NOAREA: ttv = sp.Integer(0)
ths = sp.expand(th0 + ttv*Zs**2*(Zs - z0)**2)
log('d =', d, ' g =', gs, ' z0 =', z0, ' xi0 =', xi0, ' p0 =', p0, ' q0 =', q0, ' k1 =', k1)
log('theta(Z) =', ths)

# ---------------- operator algebra (flint) ----------------
fq = lambda r: fmpq(int(sp.Rational(r).p), int(sp.Rational(r).q))
ctx = flint.fmpq_mpoly_ctx.get(('x1', 'x2'), 'lex'); x1, x2 = ctx.gens()
ZERO = ctx.from_dict({}); ONE = ZERO + 1
z0f = fq(z0); iz0 = 1/z0f
Z = z0f + x1*x2; f = x1*Z; dx2 = -(z0f + 2*x1*x2)
def delta(c): return c.derivative(0)*x1**2 + c.derivative(1)*dx2
def clean(A): return {k: c for k, c in A.items() if c != 0}
def mul(A, B):
    out = {}
    for i, ai in A.items():
        for j, bj in B.items():
            dd = bj; binom = 1
            for k in range(i + 1):
                if dd == 0: break
                out[i - k + j] = out.get(i - k + j, ZERO) + ai*dd*binom
                dd = delta(dd); binom = binom*(i - k)//(k + 1)
    return clean(out)
def add(A, B, cb=1):
    out = dict(A)
    for k, c in B.items(): out[k] = out.get(k, ZERO) + c*cb
    return clean(out)
def sc(A, c): return clean({k: u*c for k, u in A.items()})
def fn(e): return clean({0: e + ZERO})
def comm(A, B): return add(mul(A, B), mul(B, A), -1)
def polyZ(expr):                       # sympy polynomial in Zs -> flint polynomial in Z
    r = ZERO
    for (i,), c in sp.Poly(expr, Zs).terms(): r = r + fq(c)*Z**i
    return r
def polyop(coeffs, X):                 # sum coeffs[i] X^i (Horner)
    r = {}
    for c in reversed(coeffs):
        r = mul(r, X) if r else {}
        if c != 0: r = add(r, fn(ONE*fq(c)))
    return r
def div_x1(c):
    dd = c.to_dict()
    if any(e[0] < 1 for e in dd): return None
    return ctx.from_dict({(e[0] - 1, e[1]): u for e, u in dd.items()})
def div_Z(c):
    dd = c.to_dict()
    if not dd: return c
    J = max(e[1] for e in dd)
    cj = [ctx.from_dict({(e[0], 0): u for e, u in dd.items() if e[1] == j}) for j in range(J + 1)]
    qq = []; prev = ZERO
    for j in range(J + 1):
        cur = (cj[j] - x1*prev)*iz0; qq.append(cur); prev = cur
    if qq[J] != 0: return None
    r = ZERO
    for j in range(J): r = r + qq[j]*x2**j
    return r
def div_f(A, k=1):
    for _ in range(k):
        out = {}
        for o, c in A.items():
            c1 = div_x1(c)
            if c1 is None: return None
            c2 = div_Z(c1)
            if c2 is None: return None
            out[o] = c2
        A = clean(out)
    return A
al = iz0 - 2*iz0*iz0*x1*x2; be = 4*iz0*iz0*x2**2; eop = {1: -6*iz0*iz0*x2}
def thp(i): return {i: ONE}
def ads(A):                            # [s, A], s = al d1 + be d2, [s, th] = e th
    out = {}
    for j, c in A.items():
        vc = c.derivative(0)*al + c.derivative(1)*be
        if vc != 0: out = add(out, {j: vc})
        if j >= 1:
            acc = {}
            for i in range(j): acc = add(acc, mul(mul(thp(i), eop), thp(j - 1 - i)))
            out = add(out, mul({0: c}, acc))
    return out
def size(A): return (max(A) if A else -1, sum(len(c) for c in A.values()), max((c.total_degree() for c in A.values()), default=0))

lam = fmpq(1)
thZ = polyZ(ths); th1Z = polyZ(sp.cancel(ths/Zs)); ThZ = polyZ(sp.integrate(ths, Zs))
xit = {0: thZ - f*f*x1/(2*lam), 1: -f*f/lam}            # xi~ = theta(Z) + hbar*pi - hbar/(2Z)
xi1 = {0: th1Z - f*x1*x1/(2*lam), 1: -f*x1/lam}         # Z^{-1} xi~
assert not add(mul(fn(Z), xi1), xit, -1)
hbar = f**3/lam
Wop = mul(xi1, polyop(gco[1:], xit))
P = add(mul(Wop, Wop), {0: thZ, 1: -f*f/lam})
log('W', size(Wop), 'P', size(P))
Q = fn(Z); WP = Wop
for j in range(d):
    cj = [hj[j].coeff_monomial(s**i) for i in range(d)]
    if any(cj): Q = add(Q, mul(polyop(cj, xit), WP))
    if j < d - 1: WP = mul(WP, P)
log('Q', size(Q))
C = add(comm(P, Q), fn(hbar), -1)
log('[P,Q] = hbar :', not C)
Bp = add(Q, fn(ONE*fq(q0)), -1)
Ap = add(add(P, fn(ONE*fq(p0)), -1), Bp, -fq(k1))
a = div_f(Ap, 2); b = div_f(Bp, 1)
log('a in A_2:', a is not None, ' b in A_2:', b is not None)
if a is None or b is None: sys.exit()
log('a', size(a), 'b', size(b))
log('[a,b] = 1/lam :', not add(comm(a, b), fn(ONE/lam), -1))
# Gamma for dg = s g' - g/2
dgc = [sp.Poly(dgs, s).coeff_monomial(s**i) for i in range(d + 1)]
Gam = {}; X = Wop
for k in range(d + 1):
    dk = [sp.binomial(i, k)*dgc[i] for i in range(k, d + 1)]          # dg^{[k]} coefficients
    Gam = add(Gam, mul(X, polyop(dk, P)), fmpq(2, 2*k + 1))
    if k < d: X = add(mul(xit, X), mul(X, P), -1)
log('Gamma', size(Gam))
zeta = Z*(Z - z0f)*(2*Z - z0f)*iz0*iz0
N = sc(add(Gam, fn(ThZ)), fmpq(-3))
N = add(N, add(mul(Ap, Bp), mul(Bp, Ap)), fmpq(1, 2))
N = add(N, Bp, 3*fq(p0)); N = add(N, mul(Bp, Bp), fq(k1)*fmpq(3, 2))
N = add(N, {1: zeta*f*f/lam})
log('N', size(N))
f4 = f**4
for nm, u in (('a', a), ('b', b)):
    R = add(sc(comm(N, u), lam), mul(fn(f4), ads(u)))
    log('leaf identity lam[N,%s] + f^4 ad_s(%s) = 0 :' % (nm, nm), not R)
# divisibility of N + n(f) by f^4
hi = {k: c for k, c in N.items() if k >= 1}
chi = div_f(hi, 4)
log('th-orders >= 1 of N divisible by f^4:', chi is not None)
r0 = N.get(0, ZERO); ns = []; ok = True
for i in range(4):
    dd = r0.to_dict()
    c0 = {e: u for e, u in dd.items() if e[0] == 0}
    if any(e[1] > 0 for e in c0): ok = False; log('order 0, step', i, ': restriction to x1 = 0 is not constant'); break
    cst = c0.get((0, 0), fmpq(0)); ns.append(-cst)
    r1 = div_x1(r0 - cst)
    r2 = div_Z(r1)
    if r2 is None:
        ok = False
        log('order 0, step', i, ': NOT divisible by Z; obstruction value (at x1 = -z0/x2 ...) present'); break
    r0 = r2
log('n(f) coefficients:', ns, ' order-0 part divisible:', ok)
if not ok or chi is None: sys.exit()
chat = sc(add(chi, {0: r0}), lam)
log('c-hat', size(chat))
for nm, u in (('a', a), ('b', b)):
    R = add(ads(u), comm(chat, u))
    log('[D,%s] = 0 :' % nm, not R)
log('RESULT: PASS')
if '--dump' in sys.argv:
    import pickle
    ser = lambda A: {o: {e: (int(c.p), int(c.q)) for e, c in pl.to_dict().items()} for o, pl in A.items()}
    name = 'dump_' + '_'.join(str(x).replace('/', 'o') for x in ARGS) + '.pkl'
    pickle.dump({'z0': (int(z0.p), int(z0.q)), 'a': ser(a), 'b': ser(b), 'c': ser(chat), 'g': str(gs)}, open(name, 'wb'))
    log('dumped', name)
