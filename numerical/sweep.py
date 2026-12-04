"""Sign checks for Leland's Table II on a parameter grid.

Every sign is tested strictly: the finite difference must have the claimed sign and be nonzero.
The three boundary cases where the true derivative is exactly zero are excluded from the strict
test and checked separately as exact equalities. At alpha = 0 and alpha = 1 the derivative in
alpha is one sided, so the check stays inside [0, 1]. Any nonfinite value counts as a failure.
These checks are not proofs."""
import itertools, math
import numpy as np
from leland import optimum, TABLE_II

names = ["s2", "r", "a", "t"]
index = [1, 0, 2, 3]            # position of (s2, r, a, t) in the argument list (r, s2, a, t)
rs = np.linspace(0.01, 0.15, 15); ss = np.linspace(0.05, 0.80, 16)
As = np.linspace(0.0, 1.0, 11); ts = np.linspace(0.05, 0.60, 12)

def f(p, key): return optimum(*p)[key]

def deriv(p, i, key, eps=1e-6):
    q = list(p); h = eps*max(abs(q[i]), 1e-3); qp = q.copy(); qm = q.copy()
    if i == 2 and q[i] - h < 0:   qp[i] += h; return (f(qp, key) - f(q, key))/h   # forward at alpha = 0
    if i == 2 and q[i] + h > 1:   qm[i] -= h; return (f(q, key) - f(qm, key))/h   # backward at alpha = 1
    qp[i] += h; qm[i] -= h
    return (f(qp, key) - f(qm, key))/(2*h)

def zero_case(key, i, a):
    """Boundary cases where the true derivative is exactly zero."""
    if key in ("E", "VB") and i == 3 and a == 0: return True      # Leland's footnote: no effect of tau
    if key == "YS" and i == 1 and a == 1: return True             # spread = tau*sigma^2/2, free of r
    return False

fails = {}; nonfinite = 0; total = 0; tests = 0; zero_bad = 0; zero_tests = 0
for r, s, a, t in itertools.product(rs, ss, As, ts):
    p = [r, s*s, a, t]; total += 1
    for key, claims in TABLE_II.items():
        for i, c in enumerate(claims):
            if c == "U": continue
            j = index[i]
            if zero_case(key, i, a):
                # exact equality check at a second value of the parameter
                q = list(p); q[j] = p[j]*1.37 if j != 3 else min(0.9, p[j] + 0.17)
                v0, v1 = f(p, key), f(q, key); zero_tests += 1
                if not (math.isfinite(v0) and math.isfinite(v1)) or abs(v1 - v0) > 1e-12*max(1, abs(v0)): zero_bad += 1
                continue
            d = deriv(p, j, key); tests += 1
            if not math.isfinite(d): nonfinite += 1; fails.setdefault((key, names[i]), []).append((r, s, a, t, d)); continue
            if not d*c > 0:
                fails.setdefault((key, names[i]), []).append((r, s, a, t, d))
print("parameter points:", total, " r in [0.01,0.15], sigma in [0.05,0.80], alpha in [0,1], tau in [0.05,0.60]")
print("strict sign tests:", tests, " nonfinite values:", nonfinite)
for key in TABLE_II:
    for i, n in enumerate(names):
        if TABLE_II[key][i] == "U": continue
        lst = fails.get((key, n), [])
        msg = "strict sign holds everywhere" if not lst else f"FAILS at {len(lst)} points; e.g. r={lst[0][0]:.3f} sigma={lst[0][1]:.2f} alpha={lst[0][2]:.1f} tau={lst[0][3]:.2f} (derivative {lst[0][4]:.3g})"
        print(f"  {key:3s} in {n:3s} claimed {'+' if TABLE_II[key][i] > 0 else '-'}: {msg}")
print(f"exact zero cases (E and VB in tau at alpha = 0; yield spread in r at alpha = 1): {zero_tests} tests, {zero_bad} failures")
# U shape of C* in sigma^2
bad = 0; pts = 0
for r, a, t in itertools.product(rs, As, ts):
    ss2 = np.linspace(0.05, 0.80, 200)**2; c = np.array([optimum(r, x, a, t)["C"] for x in ss2])
    pts += 1
    if not np.all(np.isfinite(c)): bad += 1; continue
    d = np.sign(np.diff(c)); ch = np.sum(d[1:] != d[:-1])
    if not (d[0] < 0 and d[-1] > 0 and ch == 1): bad += 1
print(f"  C*  U shaped in sigma over [0.05,0.80]: not U shaped at {bad} of {pts} (r, alpha, tau) points")
