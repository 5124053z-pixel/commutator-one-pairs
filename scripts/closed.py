# Closed formula, exact check in Q[X^{±1}][theta]  (z = 1/X, d_z = -X theta):
#   W = z^{-1} g(d_z),  P = W^2 + d_z + 1/(2z),
#   Q = z + sum_j h_j(d_z) W P^j,   sum_j h_j(s) lam^j = sum_{k>=1} 2 g^{(k)}(lam) (s-lam)^{k-1} / ((k-1)! (2k-1)).
# Claim: [P, Q] = 1 for every polynomial g of degree >= 1.
import sys, time
from fractions import Fraction as F
from math import comb, factorial
import psdo, gtest
def polyop(c):   # sum_k c_k d_z^k  as an operator, d_z^k = (-1)^k X^k theta(theta+1)...(theta+k-1)
    A = {}
    for k, ck in enumerate(c):
        if ck: A[k] = {e: F(ck)*(-1)**k*v for e, v in gtest.rising(k).items()}
    return A
def hcoef(g):    # h[j][a] = coefficient of s^a lam^j
    d = len(g)-1; h = {}
    for k in range(1, d+1):
        gk = [g[i]*factorial(i)//factorial(i-k) if False else F(g[i])*factorial(i)/factorial(i-k) for i in range(k, d+1)]  # g^{(k)} coefficients
        for b, cb in enumerate(gk):             # lam^b
            for a in range(k):                  # (s-lam)^{k-1} = sum C(k-1,a) s^a (-lam)^{k-1-a}
                j = b + k-1-a
                h.setdefault(j, {}); h[j][a] = h[j].get(a, 0) + F(2, factorial(k-1)*(2*k-1))*cb*comb(k-1, a)*(-1)**(k-1-a)
    return h
def check(g):
    d = len(g)-1
    W = gtest.Wop(g)
    P = psdo.add(psdo.mul(W, W), {1: {0: F(1, 2), 1: F(-1)}})
    Q = {-1: {0: F(1)}}
    WPj = W
    h = hcoef(g)
    for j in range(d):
        hj = polyop([h.get(j, {}).get(a, 0) for a in range(d)])
        if hj: Q = psdo.add(Q, psdo.mul(hj, WPj))
        WPj = psdo.mul(WPj, P)
    C = psdo.add(psdo.mul(P, Q), psdo.mul(Q, P), -1)
    ordP = max(e for v in P.values() for e in v); ordQ = max(e for v in Q.values() for e in v)
    return C, ordP, ordQ
if __name__ == '__main__':
    import random
    random.seed(1)
    tests = [[0, 1], [5, 1], [0, 0, 1], [1, 0, 1], [3, -2, 1], [F(-1, 12), 0, 3], [0, 0, 0, 1], [7, -2, 0, 1], [2, 3, -5, 1], [0, 0, 0, 0, 1], [3, 1, -2, 5, 1]]
    tests += [[F(random.randint(-9, 9), random.randint(1, 5)) for _ in range(d)] + [F(random.randint(1, 9), random.randint(1, 5))] for d in (2, 3, 4, 5, 5, 6)]
    allok = True
    for g in tests:
        t = time.time(); C, oP, oQ = check(g); d = len(g)-1
        ok = C == {0: {0: F(1)}} and (oP, oQ) == (2*d, d*(2*d-1)); allok &= ok
        print('g=%s  orders=(%d,%d)  [P,Q]=%s  %s (%.1fs)' % ([str(x) for x in g], oP, oQ, '1' if C == {0: {0: F(1)}} else 'NOT 1', 'OK' if ok else 'FAIL', time.time()-t), flush=True)
    print('ALL OK' if allok else 'SOME FAILED')
