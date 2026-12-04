import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Class 2, Part B. Audit exercise, Version 1

The textbook claim: in the trade-off model, with debt chosen between zero
and an upper limit and with a strictly convex distress cost, an optimal debt
level exists and is unique.

This file compiles. Lean has verified every proof in it.
Your job: decide whether it establishes the textbook claim.
-/

namespace Version1

/-- Firm value as a function of debt. -/
def value (VU τ : ℝ) (c : ℝ → ℝ) (D : ℝ) : ℝ := VU + τ * D - c D

/-- `D` is an optimal debt level. -/
def IsOptimalDebt (V : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ D', V D' ≤ V D

/-- The distress cost is strictly convex. -/
def StrictlyConvexCost (c : ℝ → ℝ) : Prop :=
  ∀ x y, x ≠ y → c ((x + y) / 2) < (c x + c y) / 2

/-- The optimal debt level in the trade-off model is unique. -/
theorem tradeoff_unique_optimum (VU τ : ℝ) (c : ℝ → ℝ)
    (hc : StrictlyConvexCost c) (D₁ D₂ : ℝ)
    (h₁ : IsOptimalDebt (value VU τ c) D₁)
    (h₂ : IsOptimalDebt (value VU τ c) D₂) :
    D₁ = D₂ := by
  by_contra hne
  have hmid := hc D₁ D₂ hne
  have ha := h₁ ((D₁ + D₂) / 2)
  have hb := h₂ ((D₁ + D₂) / 2)
  unfold value at ha hb
  linarith

end Version1
