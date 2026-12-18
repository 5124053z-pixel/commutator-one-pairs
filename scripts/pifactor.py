# Factor the polynomial components pi_j of Q = sum_j X^{sigma_j} pi_j(theta), to look for closed forms.
import sys
from sympy import symbols, Rational as Q, factor, expand, Poly, prod
th = symbols('th')
def run(d):
    n = 2*d-1; w = d+1; N = 2*d+2; h = Q(d-1, 2)
    beta = prod([th - h + k for k in range(d)])
    lam = expand(beta.subs(th, th+w)*beta)
    r = Q(d, 2) - th
    sig = lambda j: w*n - j*(2*d+1)
    T = lambda f, s: expand(lam.subs(th, th+s)*f - lam*f.subs(th, th+N))
    U = lambda f, s: expand(r.subs(th, th+s)*f - r*f.subs(th, th+1))
    pi = expand(prod([beta.subs(th, th+k*w) for k in range(n)]))
    print('d=%d' % d)
    for j in range(1, d+1):
        s = sig(j); rho = -U(pi, sig(j-1)); f = 0; res = rho
        while res != 0:
            p = Poly(res, th); e = p.degree() - (2*d-1)
            assert e >= 0, 'non-polynomial'
            c = p.LC()/(2*d*s - N*e); f += c*th**e; res = expand(res - T(c*th**e, s))
        pi = f
        print('  j=%d sigma=%d  pi_j = %s' % (j, s, factor(pi)))
for d in map(int, sys.argv[1:]): run(d)
