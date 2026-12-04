import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-!
# The static tradeoff theory

Setting. A firm chooses a debt level `D` between zero and an upper limit
`Dbar`. Firm value is

  V(D) = VU + τ * D - c D

where `VU` is the unlevered value, `τ` is the tax rate, and `c D` is the
expected cost of financial distress.

The textbook makes three claims. They need different assumptions.

1. An optimal debt level exists.
2. The optimal debt level is unique.
3. The optimal debt level is higher when the tax rate is higher.
-/

namespace Tradeoff

/-- Firm value as a function of debt. -/
def value (VU τ : ℝ) (c : ℝ → ℝ) (D : ℝ) : ℝ := VU + τ * D - c D

/-- `D` is an optimal debt level for the value function `V` when `D` is
feasible and no feasible debt level gives higher value. -/
def IsOptimalDebt (V : ℝ → ℝ) (Dbar D : ℝ) : Prop :=
  0 ≤ D ∧ D ≤ Dbar ∧ ∀ D', 0 ≤ D' → D' ≤ Dbar → V D' ≤ V D

/-- The distress cost is strictly convex on the feasible range: the cost at
the midpoint of two different debt levels is below the average of their costs. -/
def StrictlyConvexCost (c : ℝ → ℝ) (Dbar : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ Dbar → 0 ≤ y → y ≤ Dbar → x ≠ y →
    c ((x + y) / 2) < (c x + c y) / 2

/-!
## Claim 1. Existence

Assumptions used: the feasible range is a closed bounded interval, and the
cost function is continuous on it. Convexity is not used.
The proof is the extreme value theorem.
-/

theorem exists_optimal (VU τ Dbar : ℝ) (c : ℝ → ℝ)
    (hD : 0 ≤ Dbar) (hc : ContinuousOn c (Set.Icc 0 Dbar)) :
    ∃ D, IsOptimalDebt (value VU τ c) Dbar D := by
  have hcont : ContinuousOn (value VU τ c) (Set.Icc 0 Dbar) := by
    unfold value
    exact (continuous_const.add (continuous_const.mul continuous_id)).continuousOn.sub hc
  obtain ⟨D, hDmem, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hD) hcont
  exact ⟨D, hDmem.1, hDmem.2, fun D' h0 h1 => isMaxOn_iff.mp hmax D' ⟨h0, h1⟩⟩

/-!
## Claim 2. Uniqueness

Assumption used: strict convexity of the cost. Continuity is not used.
The proof: if two different debt levels were both optimal, their midpoint
would be feasible and would give strictly higher value.
-/

theorem optimal_unique (VU τ Dbar : ℝ) (c : ℝ → ℝ)
    (hc : StrictlyConvexCost c Dbar) (D₁ D₂ : ℝ)
    (h₁ : IsOptimalDebt (value VU τ c) Dbar D₁)
    (h₂ : IsOptimalDebt (value VU τ c) Dbar D₂) :
    D₁ = D₂ := by
  by_contra hne
  obtain ⟨a0, a1, amax⟩ := h₁
  obtain ⟨b0, b1, bmax⟩ := h₂
  have hmid := hc D₁ D₂ a0 a1 b0 b1 hne
  have m0 : 0 ≤ (D₁ + D₂) / 2 := by linarith
  have m1 : (D₁ + D₂) / 2 ≤ Dbar := by linarith
  have ha := amax _ m0 m1
  have hb := bmax _ m0 m1
  unfold value at ha hb
  linarith

/-!
## Claim 3. The comparative static

Assumptions used: none on the cost function at all. No convexity, no
continuity, no derivative. The proof compares the two optima directly.
The firm with the low tax rate weakly prefers `D₁` to `D₂`. The firm with
the high tax rate weakly prefers `D₂` to `D₁`. Adding the two inequalities
gives the result.
-/

theorem optimal_increasing_in_tax (VU Dbar τ₁ τ₂ : ℝ) (c : ℝ → ℝ)
    (hτ : τ₁ < τ₂) (D₁ D₂ : ℝ)
    (h₁ : IsOptimalDebt (value VU τ₁ c) Dbar D₁)
    (h₂ : IsOptimalDebt (value VU τ₂ c) Dbar D₂) :
    D₁ ≤ D₂ := by
  obtain ⟨a0, a1, amax⟩ := h₁
  obtain ⟨b0, b1, bmax⟩ := h₂
  have ha := amax D₂ b0 b1
  have hb := bmax D₁ a0 a1
  unfold value at ha hb
  by_contra hnot
  have hlt : D₂ < D₁ := not_le.mp hnot
  nlinarith [mul_pos (sub_pos.mpr hτ) (sub_pos.mpr hlt)]

/-!
## Putting the claims together

`∃!` means "there exists exactly one".
-/

theorem exists_unique_optimal (VU τ Dbar : ℝ) (c : ℝ → ℝ)
    (hD : 0 ≤ Dbar) (hcont : ContinuousOn c (Set.Icc 0 Dbar))
    (hconv : StrictlyConvexCost c Dbar) :
    ∃! D, IsOptimalDebt (value VU τ c) Dbar D := by
  obtain ⟨D, hDopt⟩ := exists_optimal VU τ Dbar c hD hcont
  exact ⟨D, hDopt, fun D' hD' => optimal_unique VU τ Dbar c hconv D' D hD' hDopt⟩

end Tradeoff

#print axioms Tradeoff.exists_optimal
#print axioms Tradeoff.optimal_unique
#print axioms Tradeoff.optimal_increasing_in_tax
#print axioms Tradeoff.exists_unique_optimal
