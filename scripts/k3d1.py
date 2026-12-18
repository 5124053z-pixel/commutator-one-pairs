# All pairs P = z^-6 p3(theta) + z^-1 (theta + c), Q = z + z^-4 q2(theta), theta = z d/dz, p3 monic cubic, q2 quadratic.
# (z^a f(theta)) (z^b h(theta)) = z^(a+b) f(theta+b) h(theta).  [P,Q] = 1 is equivalent to E10 = 0 and E5 = 0.
from sympy import symbols, expand, Poly, groebner, solve
t, c, a2, a1, a0, b2, b1, b0 = symbols('t c a2 a1 a0 b2 b1 b0')
p = t**3 + a2*t**2 + a1*t + a0
q = b2*t**2 + b1*t + b0
E10 = expand(p.subs(t, t-4)*q - q.subs(t, t-6)*p)
E5 = expand(p.subs(t, t+1) - p + (t-4+c)*q - q.subs(t, t-1)*(t+c))
eqs = Poly(E10, t).all_coeffs() + Poly(E5, t).all_coeffs()
G = groebner(eqs, c, a2, a1, a0, b2, b1, b0, order='lex')
print('Groebner basis:', list(G.exprs))
print('solutions:', solve(eqs, [c, a2, a1, a0, b2, b1, b0], dict=True))
