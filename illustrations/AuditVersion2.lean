import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-!
# Class 2, Part B. Audit exercise, Version 2

The textbook claim: in the trade-off model, with debt chosen between zero
and an upper limit and with a strictly convex distress cost, an optimal debt
level exists and is unique.

This file compiles. Lean has verified every proof in it.
Your job: decide whether it establishes the textbook claim.
-/

namespace Version2

/-- Firm value as a function of debt. -/
def value (VU τ : ℝ) (c : ℝ → ℝ) (D : ℝ) : ℝ := VU + τ * D - c D

/-- `D` is an optimal debt level. -/
def IsOptimalDebt (V : ℝ → ℝ) (Dbar D : ℝ) : Prop :=
  0 ≤ D ∧ D ≤ Dbar ∧ ∀ D', 0 ≤ D' → D' ≤ Dbar → V D' ≤ V D

/-- The distress cost is strictly convex. -/
def StrictlyConvexCost (c : ℝ → ℝ) (Dbar : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ Dbar → 0 ≤ y → y ≤ Dbar → x ≠ y →
    c ((x + y) / 2) < (c x + c y) / 2

/-- The optimal debt level in the trade-off model exists and is unique. -/
theorem tradeoff_unique_optimum (VU τ Dbar : ℝ) (c : ℝ → ℝ)
    (hD : 0 ≤ Dbar) (hcont : Continuous c) (hc : StrictlyConvexCost c Dbar) :
    ∃! D, IsOptimalDebt (value VU τ c) Dbar D := by
  have hcontOn : ContinuousOn (value VU τ c) (Set.Icc 0 Dbar) := by
    unfold value
    exact ((continuous_const.add (continuous_const.mul continuous_id)).sub hcont).continuousOn
  obtain ⟨D, hDmem, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hD) hcontOn
  have hDopt : IsOptimalDebt (value VU τ c) Dbar D :=
    ⟨hDmem.1, hDmem.2, fun D' h0 h1 => isMaxOn_iff.mp hmax D' ⟨h0, h1⟩⟩
  refine ⟨D, hDopt, ?_⟩
  intro D' hD'
  by_contra hne
  obtain ⟨a0, a1, amax⟩ := hD'
  obtain ⟨b0, b1, bmax⟩ := hDopt
  have hmid := hc D' D a0 a1 b0 b1 hne
  have m0 : 0 ≤ (D' + D) / 2 := by linarith
  have m1 : (D' + D) / 2 ≤ Dbar := by linarith
  have ha := amax _ m0 m1
  have hb := bmax _ m0 m1
  unfold value at ha hb
  linarith

end Version2
