The claim is not well defined in Leland (1994) as stated, so the formalization below rests on one interpretation. It was written from memory and has not been compiled. Two lemmas are left as `sorry`, and only the final step is proved.

**Interpretation needed**

Leland (1994) has no cash flow variable and no book assets. The state is the unlevered asset value V, and the optimal coupon C*(V) is linear in V. Three consequences follow.

- **Market leverage:** at the optimum, D/v does not depend on V, so the claim is false for market leverage.
- **Book leverage, as formalized:** hold book assets A fixed and treat profitability as V per unit of book assets. Debt is issued at par, so book debt is D(V, C*(V)) = ℓ·V with ℓ > 0, and book leverage ℓ·V/A is strictly increasing in V.
- **After issuance:** with C fixed, book debt does not change when V rises, so book leverage is flat. That version of the claim would fail.

**Lean 4 / Mathlib**

```lean
import Mathlib

noncomputable section

namespace Leland1994

/-- Primitives of Leland (1994): riskless rate, asset volatility,
    corporate tax rate, fractional bankruptcy cost. -/
structure Params where
  r : ℝ
  σ : ℝ
  τ : ℝ
  α : ℝ
  hr  : 0 < r
  hσ  : 0 < σ
  hτ0 : 0 < τ
  hτ1 : τ < 1
  hα0 : 0 ≤ α
  hα1 : α ≤ 1

/-- X = 2r/σ². -/
def X (p : Params) : ℝ := 2 * p.r / p.σ ^ 2

/-- Endogenous default boundary is V_B = k·C, k = (1-τ)X / (r(1+X)). -/
def k (p : Params) : ℝ := (1 - p.τ) * X p / (p.r * (1 + X p))

def VB (p : Params) (C : ℝ) : ℝ := k p * C

/-- Price of a claim paying 1 at default: (V/V_B)^(-X). -/
def pB (p : Params) (V C : ℝ) : ℝ := (V / VB p C) ^ (-(X p))

/-- Debt value D(V; C). -/
def debt (p : Params) (V C : ℝ) : ℝ :=
  C / p.r + ((1 - p.α) * VB p C - C / p.r) * pB p V C

/-- Levered firm value v(V; C) = V + tax shield - bankruptcy costs. -/
def firmValue (p : Params) (V C : ℝ) : ℝ :=
  V + p.τ * C / p.r * (1 - pB p V C) - p.α * VB p C * pB p V C

/-- Leland's optimal coupon, C*(V) = V · [(1+X)h]^(-1/X), rewritten. -/
def optCoupon (p : Params) (V : ℝ) : ℝ :=
  V / k p * (p.τ / ((1 + X p) * (p.τ + p.α * p.r * k p))) ^ (1 / X p)

/-- Book leverage at issuance: debt is issued at par, so book debt is
    D(V, C*(V)); book assets A are a separate primitive. -/
def bookLeverage (p : Params) (A V : ℝ) : ℝ := debt p V (optCoupon p V) / A

def marketLeverage (p : Params) (V : ℝ) : ℝ :=
  debt p V (optCoupon p V) / firmValue p V (optCoupon p V)

/-- `optCoupon` is the model's optimum (ties the definition to the model). -/
theorem optCoupon_isMax (p : Params) (V C : ℝ) (hV : 0 < V) (hC : 0 < C) :
    firmValue p V C ≤ firmValue p V (optCoupon p V) := by
  sorry

/-- Scale invariance: optimally issued debt is proportional to V. -/
theorem debt_opt_linear (p : Params) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ V : ℝ, 0 < V → debt p V (optCoupon p V) = ℓ * V := by
  sorry

/-- THE CLAIM. Two firms with the same parameters and the same book assets:
    the one with higher asset value per unit of book assets (more
    profitable) has strictly higher book leverage. -/
theorem more_profitable_more_book_leverage (p : Params) (A V₁ V₂ : ℝ)
    (hA : 0 < A) (hV₁ : 0 < V₁) (h : V₁ < V₂) :
    bookLeverage p A V₁ < bookLeverage p A V₂ := by
  obtain ⟨ℓ, hℓ, hlin⟩ := debt_opt_linear p
  unfold bookLeverage
  rw [hlin V₁ hV₁, hlin V₂ (hV₁.trans h)]
  have hnum : ℓ * V₁ < ℓ * V₂ := mul_lt_mul_of_pos_left h hℓ
  exact div_lt_div_of_pos_right hnum hA

/-- Contrast: market leverage does not depend on profitability. -/
theorem market_leverage_invariant (p : Params) (V₁ V₂ : ℝ)
    (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) :
    marketLeverage p V₁ = marketLeverage p V₂ := by
  sorry

end Leland1994
```

**How the open lemmas go**

- **`debt_opt_linear`:** write C*(V) = c·V with c > 0. Then V/V_B = 1/(kc), so the default claim price is the constant q = (kc)^X = τ / ((1+X)(τ + αrk)), which lies in (0,1). This gives D = V·[(c/r)(1−q) + (1−α)kc·q], and the bracket is ℓ > 0.
- **`optCoupon_isMax`:** v(V; C) = V + τC/r − (τ/r + αk)·k^X·C^(1+X)·V^(−X) is strictly concave in C, and the first-order condition gives `optCoupon`.
- **`market_leverage_invariant`:** both D and v are linear in V at the optimum.

**Things to check when compiling**

- `div_lt_div_of_pos_right` has been renamed across Mathlib versions. If it fails, `by gcongr` or `(div_lt_div_iff_of_pos_right hA).mpr hnum` should work.
- The exponents in `pB` and `optCoupon` are real powers (`Real.rpow`), so the `sorry` proofs will need `Real.rpow_natCast`-style lemmas and positivity of the bases.

If you would rather define profitability as a cash flow δV over book assets (the payout-rate extension in Leland's Section VI), the theorem keeps the same form with V replaced by π·A/δ.
