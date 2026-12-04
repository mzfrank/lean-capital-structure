"""Leland (1994), unprotected debt, closed forms. V normalised to 1 (all optimal quantities are linear in V).
Equation numbers refer to the published paper."""
import numpy as np

def basic(r, s2, a, t):
    X = 2*r/s2                                                     # (5)
    m = ((1-t)*X/(r*(1+X)))**X/(1+X)
    h = (1 + X + a*(1-t)*X/t)*m
    k = (1 + X - (1-a)*(1-t)*X)*m
    return X, m, h, k

def optimum(r, s2, a, t):
    X, m, h, k = basic(r, s2, a, t)
    Cs = ((1+X)*h)**(-1/X)                                         # (21)
    Ds = Cs*(1 - k/((1+X)*h))/r                                    # (22)
    vs = 1 + (t/r)*Cs*X/(1+X)                                      # (23)
    Rs = r*(1+X)*h/((1+X)*h - k)                                   # (24)
    VBs = (m/h)**(1/X)                                             # (25)
    return dict(C=Cs, D=Ds, L=Ds/vs, R=Rs, YS=Rs - r, v=vs, E=vs - Ds, VB=VBs)

def capacity(r, s2, a, t):
    X, m, h, k = basic(r, s2, a, t)
    Cm = ((1+X)*k)**(-1/X)                                         # (19)
    Dm = Cm*(1 - k*Cm**X)/r                                        # (15) at Cmax
    return Cm, Dm

# Table II: sign claimed for an increase in (s2, r, a, t); "U" = <0 for small s2, >0 for large s2
TABLE_II = {"C": ("U", +1, -1, +1), "D": (-1, +1, -1, +1), "L": (-1, +1, -1, +1), "R": (+1, +1, -1, +1),
            "YS": (+1, -1, -1, +1), "v": (-1, +1, -1, +1), "E": (+1, -1, +1, -1), "VB": (-1, +1, -1, +1)}

def C_star_stable(r, s2, a, t):
    """Equation (21) rewritten without large powers:
    C*/V = [r(1+X)/((1-t)X)] * (1 + X + a(1-t)X/t)^(-1/X)."""
    X = 2*r/s2
    return r*(1+X)/((1-t)*X)*np.exp(-np.log1p(X + a*(1-t)*X/t)/X)
