"""Numerical check, not a proof.

At a fixed coupon C with Leland's default boundary (14), the ratio of the market value of debt
to firm value is decreasing in asset value V above the boundary, on a grid of parameter values.
"""
import numpy as np

bad = 0
n = 0
for r in [0.02, 0.04, 0.06, 0.08, 0.12]:
    for s2 in [0.01, 0.04, 0.09, 0.16, 0.36]:
        X = 2 * r / s2
        for a in [0, 0.25, 0.5, 0.75, 1]:
            for t in [0.05, 0.15, 0.35, 0.6, 0.9]:
                C = 1.0
                VB = (1 - t) * C / (r + s2 / 2)
                V = VB * np.exp(np.linspace(0.001, 6, 2000))
                p = (V / VB) ** (-X)
                D = C / r + ((1 - a) * VB - C / r) * p
                v = V + t * C / r * (1 - p) - a * VB * p
                n += 1
                if np.any(np.diff(D / v) > 1e-12):
                    bad += 1
print("cases", n, "violations", bad)
