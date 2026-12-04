Below is a Lean 4 / Mathlib formalization of the claim. I wrote it without running Lean, so it has not been compiled. A few lemma names may need small fixes, and I flag the ones I am least sure of at the end.

**How I made the claim precise**

Leland (1994) has no balance sheet, so "profitability" and "book leverage" need definitions. I used these:

1. Unlevered asset value is V = κ·π·A. Here A is book assets, π is profitability (EBIT/A), and κ > 0 is a capitalization factor, for example 1/(r − μ).
2. Book leverage is D*/A, where D* is the market value of debt at the optimal coupon.
3. Two firms are compared with the same A and the same parameters (r, σ, τ, α). They differ only in π.

The proof rests on homogeneity. The default boundary, debt value and firm value are all homogeneous of degree one in (V, C). So if C* is optimal at V, then kC* is optimal at kV, and optimal debt scales with V. Two consequences follow:

* **Market leverage** D*/v* does not depend on profitability (`market_leverage_invariant`). In market terms the claim is false.
* **Book leverage** D*/A rises with π, because V rises with π while A stays fixed (`book_leverage_increasing`). This is the sense in which the claim is true.

```lean
import Mathlib

open Real

noncomputable section

namespace Leland

/-- Leland (1994) primitives: riskless rate, asset volatility, tax rate, bankruptcy cost. -/
structure Params where
  r : ℝ
  σ : ℝ
  τ : ℝ
  α : ℝ
  hr : 0 < r
  hσ : 0 < σ
  hτ0 : 0 < τ
  hτ1 : τ < 1
  hα0 : 0 ≤ α
  hα1 : α ≤ 1

variable (P : Params)

/-- X = 2r/σ². -/
def X : ℝ := 2 * P.r / P.σ ^ 2

/-- Endogenous default boundary V_B = (1-τ)C / (r + σ²/2). -/
def VB (C : ℝ) : ℝ := (1 - P.τ) * C / (P.r + P.σ ^ 2 / 2)

/-- Present value of one dollar paid at default, p_B = (V/V_B)^(-X). -/
def pB (V C : ℝ) : ℝ := (V / VB P C) ^ (-(X P))

/-- Market value of debt. -/
def debt (V C : ℝ) : ℝ :=
  C / P.r + ((1 - P.α) * VB P C - C / P.r) * pB P V C

/-- Total levered firm value: assets + PV tax shields - PV bankruptcy costs. -/
def firmValue (V C : ℝ) : ℝ :=
  V + P.τ * C / P.r * (1 - pB P V C) - P.α * VB P C * pB P V C

/-- C is an optimal coupon for a firm with unlevered value V. -/
def IsOptimal (V C : ℝ) : Prop :=
  0 < C ∧ ∀ C', 0 < C' → firmValue P V C' ≤ firmValue P V C

/-! ### Homogeneity of degree one -/

lemma VB_smul (k C : ℝ) : VB P (k * C) = k * VB P C := by
  unfold VB; ring

lemma pB_smul {k : ℝ} (hk : k ≠ 0) (V C : ℝ) :
    pB P (k * V) (k * C) = pB P V C := by
  unfold pB
  rw [VB_smul, mul_div_mul_left _ _ hk]

lemma debt_smul {k : ℝ} (hk : k ≠ 0) (V C : ℝ) :
    debt P (k * V) (k * C) = k * debt P V C := by
  unfold debt
  rw [pB_smul P hk, VB_smul]
  ring

lemma firmValue_smul {k : ℝ} (hk : k ≠ 0) (V C : ℝ) :
    firmValue P (k * V) (k * C) = k * firmValue P V C := by
  unfold firmValue
  rw [pB_smul P hk, VB_smul]
  ring

/-- Scaling the firm scales the optimal coupon. -/
theorem optimal_scale {k V C : ℝ} (hk : 0 < k) (h : IsOptimal P V C) :
    IsOptimal P (k * V) (k * C) := by
  have hk0 : k ≠ 0 := hk.ne'
  refine ⟨mul_pos hk h.1, fun C' hC' => ?_⟩
  have hC : k * (C' / k) = C' := by field_simp
  calc firmValue P (k * V) C'
      = firmValue P (k * V) (k * (C' / k)) := by rw [hC]
    _ = k * firmValue P V (C' / k) := firmValue_smul P hk0 V (C' / k)
    _ ≤ k * firmValue P V C :=
        mul_le_mul_of_nonneg_left (h.2 _ (div_pos hC' hk)) hk.le
    _ = firmValue P (k * V) (k * C) := (firmValue_smul P hk0 V C).symm

/-- Debt is strictly positive for a solvent firm with a positive coupon. -/
lemma debt_pos {V C : ℝ} (hC : 0 < C) (hV : VB P C < V) : 0 < debt P V C := by
  have hd : 0 < P.r + P.σ ^ 2 / 2 :=
    add_pos_of_pos_of_nonneg P.hr (by positivity)
  have hVB : 0 < VB P C := div_pos (mul_pos (sub_pos.mpr P.hτ1) hC) hd
  have hX : 0 < X P := div_pos (mul_pos two_pos P.hr) (pow_pos P.hσ 2)
  have h1 : 1 < V / VB P C := (one_lt_div hVB).mpr hV
  have hp1 : pB P V C < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg h1 (neg_lt_zero.mpr hX)
  have hp0 : 0 ≤ pB P V C := Real.rpow_nonneg (le_of_lt (lt_trans one_pos h1)) _
  have hrw : debt P V C
      = C / P.r * (1 - pB P V C) + (1 - P.α) * VB P C * pB P V C := by
    unfold debt; ring
  rw [hrw]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (div_pos hC P.hr) (sub_pos.mpr hp1))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr P.hα1) hVB.le) hp0)

/-! ### Leverage results -/

/-- Market leverage D/v does not depend on firm scale, hence not on profitability. -/
theorem market_leverage_invariant {k : ℝ} (hk : 0 < k) (V C : ℝ) :
    debt P (k * V) (k * C) / firmValue P (k * V) (k * C)
      = debt P V C / firmValue P V C := by
  rw [debt_smul P hk.ne', firmValue_smul P hk.ne']
  exact mul_div_mul_left _ _ hk.ne'

/-- **Main claim.** Fix book assets A and capitalization factor κ, so that
unlevered value is V = κ·π·A. If firm 1 (profitability π₁) chooses an optimal
coupon C₁ and is solvent, then a more profitable firm 2 (π₂ > π₁) has an
optimal coupon (π₂/π₁)·C₁, and at that optimum its book leverage D/A is
strictly higher. -/
theorem book_leverage_increasing
    {κ A π₁ π₂ C₁ : ℝ} (hA : 0 < A) (hπ₁ : 0 < π₁) (hπ : π₁ < π₂)
    (hopt : IsOptimal P (κ * π₁ * A) C₁) (hsolv : VB P C₁ < κ * π₁ * A) :
    IsOptimal P (κ * π₂ * A) ((π₂ / π₁) * C₁) ∧
      debt P (κ * π₁ * A) C₁ / A
        < debt P (κ * π₂ * A) ((π₂ / π₁) * C₁) / A := by
  have hk1 : 1 < π₂ / π₁ := (one_lt_div hπ₁).mpr hπ
  have hk0 : 0 < π₂ / π₁ := lt_trans one_pos hk1
  have hV : κ * π₂ * A = (π₂ / π₁) * (κ * π₁ * A) := by
    rw [div_mul_eq_mul_div, eq_div_iff hπ₁.ne']; ring
  have hD : 0 < debt P (κ * π₁ * A) C₁ := debt_pos P hopt.1 hsolv
  rw [hV]
  refine ⟨optimal_scale P hk0 hopt, ?_⟩
  rw [debt_smul P hk0.ne', div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left hD hk1) (inv_pos.mpr hA)

end Leland
```

**Caveats**

1. **Multiple optima.** The theorem shows that the scaled coupon is optimal for the more profitable firm and gives it higher book leverage. It does not rule out a second optimal coupon with lower debt. To get "every optimal choice has more book leverage," add the hypothesis that the optimal coupon at V₂ is unique, or prove that v is strictly concave in C.
2. **Existence and solvency are assumed.** I took the existence of an optimum and solvency at issuance (V > V_B) as hypotheses. I did not derive them from Leland's closed-form C*. At the true optimum both hold, but proving that needs the explicit formula.
3. **The result depends on the mapping from π to V.** It needs V to rise with π while book assets stay fixed. If book assets are taken to be proportional to market value, book leverage is constant too, just like market leverage.
4. **Names to check when compiling.** These are the ones I am least sure of: `Real.rpow_lt_one_of_one_lt_of_neg`, `lt_mul_of_one_lt_left`, `div_mul_eq_mul_div` and `mul_div_mul_left`. Some Mathlib versions have renamed or changed their argument order. Also, `field_simp` in `optimal_scale` may need `hk0` passed explicitly.

This could slot into the planned "Verifiably Correct Corporate Capital Structure" article as the Leland entry. It shows Lean forcing a choice between book and market leverage that the informal claim leaves open.
