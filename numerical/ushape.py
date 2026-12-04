import numpy as np, itertools
from leland import optimum, C_star_stable
print("check against (21) at the base case:", C_star_stable(0.06, 0.04, 0.5, 0.35), optimum(0.06, 0.04, 0.5, 0.35)["C"])
rs = np.linspace(0.01, 0.15, 15); As = np.linspace(0.0, 1.0, 11); ts = np.linspace(0.05, 0.60, 12)
sig = np.exp(np.linspace(np.log(0.005), np.log(10.0), 3000)); bad = []; mins = []
for r, a, t in itertools.product(rs, As, ts):
    c = C_star_stable(r, sig**2, a, t); d = np.sign(np.diff(c)); d = d[d != 0]; ch = np.sum(d[1:] != d[:-1])
    mins.append(sig[c.argmin()])
    if not (d[0] < 0 and d[-1] > 0 and ch == 1): bad.append((r, a, t, d[0], d[-1], ch))
mins = np.array(mins)
print(f"C* U-shaped in sigma over [0.005, 10]: fails at {len(bad)} of {len(mins)} (r, alpha, tau) points")
print(f"sigma at which C* is smallest: min {mins.min():.3f}, median {np.median(mins):.3f}, max {mins.max():.3f}")
print(f"share of points whose minimum lies outside [0.05, 0.80]: {np.mean((mins < 0.05) | (mins > 0.80)):.3f}")
