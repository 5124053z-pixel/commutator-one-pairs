"""g = s^2: base points z0 where the affine curve is singular (hand elimination).
With T = X^2 - (64/9) lam^3 - z^2/3:  chi = T^2 - (8/27) z^3 X - (16/81) lam - (4/27) z^4.
chi_X = 0  <=>  X = 2 z^3/(27 T);   chi_lam = 0  <=>  lam^2 T = -1/216."""
import sympy as sp
T, z = sp.symbols('T z')
R = sp.Rational
lamT = R(81, 16) * (T**3 - R(16, 729) * z**6 - R(4, 27) * z**4 * T)      # from chi = 0
F = sp.expand(T**3 + z**2 * T**2 / 3 - R(4, 729) * z**6 - R(8, 243) * lamT)  # definition of T
G = sp.expand(lamT**2 + T / 216)
print('F =', sp.factor(F))
print('Res_T(F,G) =', sp.factor(sp.resultant(F, G, T)))
