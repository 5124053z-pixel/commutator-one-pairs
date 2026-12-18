# Universal bottom-up check.  s-representation: [d_s, s] = 1, J = d_s^{-1}, z = -d_s, z^{-1} = -J.
# g has free jets g0..gd with g^{(d+1)} = 0.  W = -J g,  xi = s - J/2,  P = xi + W^2.
# Elements: {m: poly} meaning sum_m J^m y_m.   y J^m = sum_k C(m+k-1,k) J^{m+k} y^{(k)}.
# Chain: Q_0 = -J^{-1} (= z),  [xi, Q_K] = -[W^2, Q_{K-1}].  Claim: [W^2, Q_d] = 0, hence [P, sum Q_K] = 1.
import sys, time
from sympy import QQ, ring, binomial
def setup(d):
    R, *g = ring(['g%d' % i for i in range(d+1)], QQ)
    def D(p):
        r = R.zero
        for i in range(d): r += p.diff(g[i]) * g[i+1]
        return r
    def gb(m, k):   # C(m+k-1, k), generalized
        return QQ(int(binomial(m+k-1, k)))
    def mul(A, B):
        C = {}
        for a, y in A.items():
            for b, u in B.items():
                k = 0; yk = y
                while yk != 0:
                    c = gb(b, k)
                    if c: C[a+b+k] = C.get(a+b+k, R.zero) + c*yk*u
                    k += 1; yk = D(yk)
        return {m: p for m, p in C.items() if p != 0}
    def add(A, B, s=1):
        C = dict(A)
        for m, p in B.items(): C[m] = C.get(m, R.zero) + s*p
        return {m: p for m, p in C.items() if p != 0}
    def comm(A, B): return add(mul(A, B), mul(B, A), -1)
    def adxi(A):
        C = {}
        for m, y in A.items():
            if m: C[m+1] = C.get(m+1, R.zero) + m*y
            k = 1; yk = D(y)
            while yk != 0:
                C[m+1+k] = C.get(m+1+k, R.zero) + yk/2
                k += 1; yk = D(yk)
        return {m: p for m, p in C.items() if p != 0}
    def adxi_inv(Y):
        Y = dict(Y); X = {}
        while Y:
            m = min(Y)
            assert m >= 2, 'obstruction at J^%d' % m
            t = {m-1: Y[m]/(m-1)}
            X = add(X, t); Y = add(Y, adxi(t), -1)
        return X
    return R, g, mul, add, comm, adxi, adxi_inv
def chain(d, verbose=False):
    R, g, mul, add, comm, adxi, adxi_inv = setup(d)
    W = {1: -g[0]}; V = mul(W, W)
    Q = [{-1: -R.one}]
    for K in range(1, d+2):
        rhs = comm(V, Q[-1])
        if not rhs: break
        Q.append(adxi_inv({m: -p for m, p in rhs.items()}))
    return R, g, W, V, Q, (mul, add, comm, adxi)
if __name__ == '__main__':
    d = int(sys.argv[1]); t = time.time()
    R, g, W, V, Q, ops = chain(d)
    print('d=%d: chain stops after Q_%d  -> %s   (%.1fs)' % (d, len(Q)-1, 'THEOREM HOLDS for all g of degree <= %d' % d if len(Q)-1 <= d else 'FAILS: Q_%d != 0' % (d+1), time.time()-t))
    if len(sys.argv) > 2:
        for K, q in enumerate(Q):
            print('Q_%d =' % K, {m: str(p) for m, p in sorted(q.items())})
