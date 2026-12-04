"""Numerical checks of the hand proof that optimal leverage L* rises with X = 2r/sigma^2.
With y = bX, b = 1 + a(1-t)/t, phi = (1+y)^(-b/y), c0 = 1 + (1-t) b:
   L*(X) = phi (c0 + bX) / ((1 + bX)(1 - t + t phi))."""
import numpy as np, itertools
from leland import optimum

def L_formula(X, a, t):
    b = 1 + a*(1-t)/t; y = b*X; phi = (1+y)**(-1/X); c0 = 1 + (1-t)*b
    return phi*(c0 + b*X)/((1 + b*X)*(1 - t + t*phi))

# 1. the closed form agrees with Leland's (21)-(25)
err = max(abs(L_formula(2*r/s2, a, t) - optimum(r, s2, a, t)["L"])
          for r, s2, a, t in itertools.product([0.02, 0.06, 0.1], [0.01, 0.04, 0.2], [0, 0.5, 1], [0.1, 0.35, 0.6]))
print(f"1. closed form for L* matches Leland's equations: max error {err:.1e}")

# 2. the derivative condition: d log L*/dX equals the expression in the proof
def dlogL(X, a, t):
    b = 1 + a*(1-t)/t; y = b*X; phi = (1+y)**(-1/X); c0 = 1 + (1-t)*b
    dlogphi = (np.log1p(y) - y/(1+y))/X**2
    return dlogphi*(1-t)/(1-t+t*phi) - b*(c0-1)/((c0+y)*(1+y))
worst = 0
for X, a, t in itertools.product(np.exp(np.linspace(-4, 4, 40)), [0, 0.3, 1], [0.1, 0.35, 0.6]):
    h = 1e-6*X; fd = (np.log(L_formula(X+h, a, t)) - np.log(L_formula(X-h, a, t)))/(2*h)
    worst = max(worst, abs(fd - dlogL(X, a, t))/max(1e-12, abs(fd)))
print(f"2. analytic derivative of log L* matches finite differences: max relative error {worst:.1e}")

# 3. the final inequality: (2 + y)(1 - (1+y)^(-1/y)) > 1 for all y > 0
y = np.exp(np.linspace(np.log(1e-6), np.log(1e8), 200001))
g = (2+y)*(1 - np.exp(-np.log1p(y)/y))
print(f"3. (2+y)(1 - (1+y)^(-1/y)) over y in [1e-6, 1e8]: minimum {g.min():.6f} (needs > 1); limit at y -> 0 is 2(1 - 1/e) = {2*(1-np.exp(-1)):.6f}")

# 4. the derivative is positive everywhere on a wide grid
neg = sum(dlogL(X, a, t) <= 0 for X, a, t in itertools.product(np.exp(np.linspace(-6, 6, 400)), np.linspace(0, 1, 21), np.linspace(0.02, 0.98, 49)))
print(f"4. points where d log L*/dX <= 0: {neg} of {400*21*49}")
