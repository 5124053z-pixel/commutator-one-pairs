"""Independent check in A_2(Q) = Q<x1,x2,d1,d2>: symbols in (x1,x2,p1,p2), normal order (x on the left),
A*B = sum_k (1/k!) d_p^k A . d_x^k B.  Reads a dump of gen.py (operators a, b, c as polynomials in th with
coefficients in Q[x1,x2]) and expands th = x1^2 d1 - (z0 + 2 x1 x2) d2 with the star product.
Checks the six relations of phi: x1 -> f, d1 -> D = s + c, d2 -> a, x2 -> b (lam = 1).  Does not use gen.py."""
import flint, pickle, time, sys
T0 = time.time()
ctx = flint.fmpq_mpoly_ctx.get(('x1', 'x2', 'p1', 'p2'), 'lex')
x1, x2, p1, p2 = ctx.gens()
ZERO = ctx.from_dict({})
def star(A, B):
    tot = ZERO; f1 = 1; k1 = 0; A1 = A; B1 = B
    while A1 != 0 and B1 != 0:
        A2 = A1; B2 = B1; k2 = 0; f2 = 1
        while A2 != 0 and B2 != 0:
            tot = tot + A2*B2*flint.fmpq(1, f1*f2)
            k2 += 1; f2 *= k2; A2 = A2.derivative(3); B2 = B2.derivative(1)
        k1 += 1; f1 *= k1; A1 = A1.derivative(2); B1 = B1.derivative(0)
    return tot
comm = lambda A, B: star(A, B) - star(B, A)
d = pickle.load(open(sys.argv[1], 'rb'))
z0 = flint.fmpq(*d['z0']); iz0 = 1/z0
f = x1*(z0 + x1*x2)
th = x1**2*p1 - (z0 + 2*x1*x2)*p2
s = (iz0 - 2*iz0*iz0*x1*x2)*p1 + 4*iz0*iz0*x2**2*p2
maxo = max(max(d[k]) for k in ('c', 'a', 'b'))
thp = [ZERO + 1]
for k in range(maxo): thp.append(star(thp[-1], th))
print('powers of th up to %d (%.0fs)' % (maxo, time.time() - T0), flush=True)
def load(D):
    r = ZERO
    for o, cf in D.items():
        c = ctx.from_dict({(e[0], e[1], 0, 0): flint.fmpq(pq[0], pq[1]) for e, pq in cf.items()})
        r = r + c*thp[o]          # coefficient on the left: ordinary product = star product
    return r
c = load(d['c']); a = load(d['a']); b = load(d['b'])
D = s + c
tdeg = lambda P: max(sum(e) for e in P.to_dict())
print('g =', d['g'], ' z0 =', z0)
print('terms: D %d, a %d, b %d ; total degrees %d, %d, %d (%.0fs)' % (len(D), len(a), len(b), tdeg(D), tdeg(a), tdeg(b), time.time() - T0), flush=True)
print('[a,b] =', comm(a, b), '(%.0fs)' % (time.time() - T0), flush=True)
print('[D,f] =', comm(D, f), flush=True)
print('[a,f] =', comm(a, f), '  [b,f] =', comm(b, f), flush=True)
print('[D,a] =', comm(D, a), '(%.0fs)' % (time.time() - T0), flush=True)
print('[D,b] =', comm(D, b), '(%.0fs)' % (time.time() - T0), flush=True)
