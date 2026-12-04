import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Class 2, Part B. Audit exercise, Version 3

The textbook claim: in the trade-off model, with debt chosen between zero
and an upper limit and with a strictly convex distress cost, an optimal debt
level exists and is unique.

This file compiles. Lean has verified every proof in it.
Your job: decide whether it establishes the textbook claim.
-/

namespace Version3

/-- Firm value as a function of debt. -/
def value (VU τ : ℝ) (c : ℝ → ℝ) (D : ℝ) : ℝ := VU + τ * D - c D

/-- `D` is an optimal debt level. -/
def IsOptimalDebt (V : ℝ → ℝ) (Dbar D : ℝ) : Prop :=
  0 ≤ D ∧ D ≤ Dbar ∧ ∀ D', 0 ≤ D' → D' ≤ Dbar → V D' ≤ V D

/-- The distress cost is convex. -/
def ConvexCost (c : ℝ → ℝ) (Dbar : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ Dbar → 0 ≤ y → y ≤ Dbar →
    c ((x + y) / 2) ≤ (c x + c y) / 2

/-- The interior optimal debt level in the trade-off model is unique.
The tax rate is positive, there is no distress cost without debt, the cost
is convex, and distress costs are large enough to matter at every positive
debt level. -/
theorem tradeoff_unique_optimum (VU τ Dbar : ℝ) (c : ℝ → ℝ)
    (hτ : 0 < τ) (hc0 : c 0 = 0) (hc : ConvexCost c Dbar)
    (hcost : ∀ D, 0 < D → τ * D < c D)
    (D₁ D₂ : ℝ)
    (h₁ : IsOptimalDebt (value VU τ c) Dbar D₁) (hint₁ : 0 < D₁)
    (h₂ : IsOptimalDebt (value VU τ c) Dbar D₂) (hint₂ : 0 < D₂) :
    D₁ = D₂ := by
  obtain ⟨a0, a1, amax⟩ := h₁
  obtain ⟨b0, b1, bmax⟩ := h₂
  have hDbar : 0 ≤ Dbar := by linarith
  have ha := amax 0 le_rfl hDbar
  have hb := bmax 0 le_rfl hDbar
  have ka := hcost D₁ hint₁
  have kb := hcost D₂ hint₂
  unfold value at ha hb
  rw [hc0] at ha hb
  linarith

end Version3
