# Check the trace lemma: A = sum_k P^k v (x) phi P^{m-k}, v in ker P^{m+1} (downward, top x^t), phi in coker P^{m+1} (upward, bottom x^{s+delta}).
# (i) tau_A(X^delta g) = chain functional(g); (ii) tau_A([P, X^a th^e]) = 0.
import sys
from fractions import Fraction as Fr
d = int(sys.argv[1]); KM = int(sys.argv[2]); n = 2*d-1; w = d+1; N = 2*d+2; h = Fr(d-1, 2)
def beta(x):
    p = Fr(1)
    for k in range(d): p *= x - h + k
    return p
lam = lambda x: beta(x+w)*beta(x); r = lambda x: Fr(d, 2) - x
def P(v):
    o = {}
    for x, c in v.items():
        for y, a in ((x+N, lam(x)), (x+1, r(x))):
            if a: o[y] = o.get(y, 0) + c*a
    return {k: c for k, c in o.items() if c}
def Pk(v, k):
    for _ in range(k): v = P(v)
    return v
def phiP(ph):  # (phi P)_x = lam(x) phi_{x+N} + r(x) phi_{x+1}
    o = {}
    for y, c in ph.items():
        for x, a in ((y-N, lam(y-N)), (y-1, r(y-1))):
            if a: o[x] = o.get(x, 0) + c*a
    return {k: c for k, c in o.items() if c}
def op(a, e, v):  # X^a th^e on vector
    return {x+a: c*x**e for x, c in v.items() if c*x**e}
def pair(ph, v): return sum(c*ph.get(x, 0) for x, c in v.items())
sig = lambda j: w*n - j*(2*d+1)
allok = True
for j in range(1, d+1):
    s_ = sig(j); delta = s_ + N
    for k1 in range(2*d+1):
        if k1 == d: continue
        t = h - k1 - s_
        for k2 in range(2*d+1):
            if k2 == d: continue
            sx = h - k2
            if not ((sx - t) % N == 0 and sx >= t): continue
            m = int((sx - t)/N)
            # v: downward, solve P^{m+1} v = 0 order by order
            v = {t: Fr(1)}
            for K in range(1, KM+1):
                z = t - K*(N-1)
                tgt = sx + N - K*(N-1)
                cur = Pk(v, m+1).get(tgt, 0)
                den = Fr(1)
                for l in range(m+1): den *= lam(z + l*N)
                v[z] = -cur/den
            ph = {sx + delta: Fr(1)}
            for K in range(1, KM+1):
                y = sx + delta + K*(N-1)
                yy = y - (m+1)*N
                # (phi P^{m+1})(x^{yy}) = 0
                cur = Fr(0); q = {yy: Fr(1)}; q = Pk(q, m+1)
                cur = pair(ph, q)
                den = Fr(1)
                for l in range(m+1): den *= lam(yy + l*N)
                ph[y] = -cur/den
            Pv = [Pk(v, k) for k in range(m+1)]
            phs = [ph]
            for _ in range(m): phs.append(phiP(phs[-1]))
            def tau(apply):   # apply: vector -> vector (operator Y)
                return sum(pair(phs[m-k], apply(Pv[k])) for k in range(m+1))
            # chain functional
            def chain(e):
                tot = Fr(0)
                for i in range(m+1):
                    a = Fr(1)
                    for l in range(i): a *= lam(t + l*N)
                    for l in range(i+1, m+1): a *= lam(t + s_ + l*N)
                    tot += a*(t + i*N)**e
                return tot
            ok1 = all(tau(lambda u, e=e: op(delta, e, u)) == chain(e) for e in range(6))
            # commutator test with components a in a window where truncation is exact
            ok2 = True
            for a in range(delta - N - 3, delta - N + 2*(N-1)):
                for e in range(4):
                    val = tau(lambda u: {kk: c for kk, c in [(k_, P(op(a, e, u)).get(k_, 0) - op(a, e, P(u)).get(k_, 0)) for k_ in set(P(op(a, e, u))) | set(op(a, e, P(u)))] if c})
                    if val != 0: ok2 = False
            allok &= ok1 and ok2
            print('d=%d j=%d chain (k1=%d,k2=%d,m=%d): tau=chain on X^delta: %s ; tau([P,.])=0: %s' % (d, j, k1, k2, m, ok1, ok2))
print('ALL OK' if allok else 'FAIL')
