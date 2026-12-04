Below is a Lean 4 / Mathlib formalization. I wrote it without access to a Lean toolchain, so it is not compiled or checked. Expect small syntax fixes. All proofs are `sorry`; this is a statement-level formalization.

The claim does not pin down "profitable" or "book leverage," so I made two choices that you should confirm.

1. Profitability is the payout rate delta. In Leland (1994) EBIT is delta times V, so delta is cash flow per dollar of asset value. V alone is not a profitability measure, because the model is scale invariant: the optimal coupon is proportional to V.
2. Book leverage is the principal of the perpetual debt, C/r, divided by the unlevered asset value V. Market leverage would be D/v.

```lean
import Mathlib

open Real

namespace Leland94

/-- Primitives of Leland (1994): riskless rate r, asset volatility sigma,
payout rate delta (EBIT = delta * V), corporate tax rate tau,
proportional bankruptcy cost alpha. -/
structure Params where
  r : ℝ
  σ : ℝ
  δ : ℝ
  τ : ℝ
  α : ℝ
  hr : 0 < r
  hσ : 0 < σ
  hδ : 0 ≤ δ
  hτ : 0 < τ ∧ τ < 1
  hα : 0 ≤ α ∧ α < 1

namespace Params
variable (p : Params)

/-- Drift of log V under the risk neutral measure. -/
noncomputable def ν : ℝ := p.r - p.δ - p.σ ^ 2 / 2

/-- Exponent on the price of a claim paid at bankruptcy. -/
noncomputable def lam : ℝ :=
  (p.ν + Real.sqrt (p.ν ^ 2 + 2 * p.r * p.σ ^ 2)) / p.σ ^ 2

/-- Endogenous bankruptcy barrier for coupon C (smooth pasting). -/
noncomputable def VB (C : ℝ) : ℝ :=
  (1 - p.τ) * C * p.lam / (p.r * (1 + p.lam))

/-- Total firm value v(V; C): assets, plus tax shield, less bankruptcy cost. -/
noncomputable def totalValue (V C : ℝ) : ℝ :=
  V + (p.τ * C / p.r) * (1 - (V / p.VB C) ^ (-p.lam))
    - p.α * p.VB C * (V / p.VB C) ^ (-p.lam)

/-- Book leverage: face value of perpetual debt, C / r, over asset value V. -/
noncomputable def bookLeverage (V C : ℝ) : ℝ := (C / p.r) / V

/-- C maximizes firm value among coupons that leave the firm solvent at V. -/
def IsOptimalCoupon (V C : ℝ) : Prop :=
  0 < C ∧ p.VB C < V ∧
  ∀ C' : ℝ, 0 < C' → p.VB C' < V → p.totalValue V C' ≤ p.totalValue V C

end Params

/-- Two firms that differ only in profitability delta. -/
def SameExceptPayout (p q : Params) : Prop :=
  p.r = q.r ∧ p.σ = q.σ ∧ p.τ = q.τ ∧ p.α = q.α

/-- The claim as stated: holding everything else fixed, the more profitable
firm (higher delta) chooses strictly higher book leverage. -/
def MoreProfitableMoreBookLeverage : Prop :=
  ∀ (p q : Params), SameExceptPayout p q → p.δ < q.δ →
  ∀ (V Cp Cq : ℝ), 0 < V →
    p.IsOptimalCoupon V Cp → q.IsOptimalCoupon V Cq →
    p.bookLeverage V Cp < q.bookLeverage V Cq

/-- Check 1: optimal book leverage does not depend on firm size V,
since totalValue and VB are homogeneous of degree one in (V, C). -/
theorem bookLeverage_scale_free (p : Params) {V C : ℝ} (hV : 0 < V) (k : ℝ) (hk : 0 < k)
    (h : p.IsOptimalCoupon V C) : p.IsOptimalCoupon (k * V) (k * C) ∧
    p.bookLeverage (k * V) (k * C) = p.bookLeverage V C := by
  sorry

/-- Check 2: the opposite comparative static, which is what Leland's
numerical results suggest (leverage falls as the payout rate rises).
Whether the inequality is strict everywhere in parameter space is what
the Lean check should settle. -/
theorem payout_lowers_bookLeverage :
    ∀ (p q : Params), SameExceptPayout p q → p.δ < q.δ →
    ∀ (V Cp Cq : ℝ), 0 < V →
      p.IsOptimalCoupon V Cp → q.IsOptimalCoupon V Cq →
      q.bookLeverage V Cq ≤ p.bookLeverage V Cp := by
  sorry

/-- So the claim, read this way, should be refutable. -/
theorem not_moreProfitableMoreBookLeverage : ¬ MoreProfitableMoreBookLeverage := by
  sorry

end Leland94
```

What the formalization shows:
- Leland (1994) has no separate profitability variable. The only profitability margin is delta, and the model's size variable V gives no leverage differences at all (Check 1).
- With delta as profitability, my recollection of Leland's comparative statics is that optimal leverage falls as delta rises. That is the opposite of the claim, hence `payout_lowers_bookLeverage` and `not_moreProfitableMoreBookLeverage`. I have not proved this.
- The statement of the claim is `MoreProfitableMoreBookLeverage`. The target to prove in Lean is its negation.

Caveats:
- The closed forms for `lam`, `VB` and `totalValue` are from memory of the model with payout rate delta and a perpetual coupon.
- Optimal-coupon existence and uniqueness are not asserted. `IsOptimalCoupon` only says C is a maximizer.
- The coupon C' ranges over solvent choices only, i.e. VB(C') < V.
- If you prefer market leverage D/v, replace `bookLeverage` with D/v. That requires adding the equity value E(V) = V - (1-τ)C/r + ((1-τ)C/r - VB)(V/VB)^(-lam) and setting D = v - E.
