import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Profitability in the tradeoff model

Question: does a more profitable firm choose more debt?

In the theorems on the extended model, `π₁` and `π₂` are two profit levels.
The hypothesis `hdiff` is what orders them.
-/

namespace Profit

def value (VU τ : ℝ) (c : ℝ → ℝ) (D : ℝ) : ℝ := VU + τ * D - c D

def IsOptimalDebt (V : ℝ → ℝ) (Dbar D : ℝ) : Prop :=
  0 ≤ D ∧ D ≤ Dbar ∧ ∀ D', 0 ≤ D' → D' ≤ Dbar → V D' ≤ V D

/-- In the baseline model profitability enters only through unlevered value.
The set of optimal debt levels does not depend on unlevered value. -/
theorem optimal_indep_of_unlevered_value (VU VU' τ Dbar : ℝ) (c : ℝ → ℝ) (D : ℝ)
    (h : IsOptimalDebt (value VU τ c) Dbar D) :
    IsOptimalDebt (value VU' τ c) Dbar D := by
  obtain ⟨h0, h1, hmax⟩ := h
  refine ⟨h0, h1, ?_⟩
  intro D' a b
  have := hmax D' a b
  unfold value at this ⊢
  linarith

/-- Extended model: the distress cost `c π D` depends on profit `π`.
First force. Assume that higher profit strictly lowers the extra cost of
extra debt. Then the optimal debt level is weakly higher at higher profit. -/
theorem optimal_increasing_in_profit (VU : ℝ → ℝ) (τ Dbar π₁ π₂ : ℝ) (c : ℝ → ℝ → ℝ)
    (hdiff : ∀ D D', 0 ≤ D → D' ≤ Dbar → D < D' → c π₂ D' - c π₂ D < c π₁ D' - c π₁ D)
    (D₁ D₂ : ℝ)
    (h₁ : IsOptimalDebt (value (VU π₁) τ (c π₁)) Dbar D₁)
    (h₂ : IsOptimalDebt (value (VU π₂) τ (c π₂)) Dbar D₂) :
    D₁ ≤ D₂ := by
  obtain ⟨a0, a1, amax⟩ := h₁
  obtain ⟨b0, b1, bmax⟩ := h₂
  have ha := amax D₂ b0 b1
  have hb := bmax D₁ a0 a1
  unfold value at ha hb
  by_contra hnot
  have hlt : D₂ < D₁ := not_le.mp hnot
  have hd := hdiff D₂ D₁ b0 a1 hlt
  linarith

/-- Second force. Assume instead that higher profit strictly raises the extra
cost of extra debt, as when profitable firms have more intangible assets and
growth opportunities at risk. Then the optimal debt level is weakly lower at
higher profit. -/
theorem optimal_decreasing_in_profit (VU : ℝ → ℝ) (τ Dbar π₁ π₂ : ℝ) (c : ℝ → ℝ → ℝ)
    (hdiff : ∀ D D', 0 ≤ D → D' ≤ Dbar → D < D' → c π₁ D' - c π₁ D < c π₂ D' - c π₂ D)
    (D₁ D₂ : ℝ)
    (h₁ : IsOptimalDebt (value (VU π₁) τ (c π₁)) Dbar D₁)
    (h₂ : IsOptimalDebt (value (VU π₂) τ (c π₂)) Dbar D₂) :
    D₂ ≤ D₁ := by
  obtain ⟨a0, a1, amax⟩ := h₁
  obtain ⟨b0, b1, bmax⟩ := h₂
  have ha := amax D₂ b0 b1
  have hb := bmax D₁ a0 a1
  unfold value at ha hb
  by_contra hnot
  have hlt : D₁ < D₂ := not_le.mp hnot
  have hd := hdiff D₁ D₂ a0 b1 hlt
  linarith

/-- The leverage ratio in the baseline model. Hold the debt level `D` fixed, as
`optimal_indep_of_unlevered_value` says the optimum is. If `D` is positive and firm value is
positive, a higher unlevered value gives a strictly lower ratio of debt to firm value. -/
theorem leverage_ratio_decreasing_in_unlevered_value (VU VU' τ : ℝ) (c : ℝ → ℝ) (D : ℝ)
    (hD : 0 < D) (hV : 0 < value VU τ c D) (h : VU < VU') :
    D / value VU' τ c D < D / value VU τ c D := by
  apply div_lt_div_of_pos_left hD hV
  unfold value; linarith

end Profit

#print axioms Profit.optimal_indep_of_unlevered_value
#print axioms Profit.optimal_increasing_in_profit
#print axioms Profit.optimal_decreasing_in_profit
#print axioms Profit.leverage_ratio_decreasing_in_unlevered_value
