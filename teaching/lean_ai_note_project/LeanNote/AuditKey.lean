import Mathlib

/-!
# Key for the audit exercise. Open it only after you have written your answers.

Version 1 changes a definition. "Optimal" there means optimal over all real
numbers, including negative debt, with no upper limit. The uniqueness proof
is valid for that object. It is not the textbook object, and the file never
claims existence. Example A shows an "optimal debt level" of minus one half
under the Version 1 definition. Examples B and E show that an optimum under
that definition need not exist. The cost in Example B is zero, which is not
strictly convex. The cost in Example E is strictly convex.

Version 2 comes closest to the textbook claim. It assumes that the cost is
continuous, which the claim does not mention. Example F shows that the claim
is false without continuity.

Version 3 has hypotheses that cannot all hold. `hcost` says the tax shield
is below the distress cost at every positive debt level, so zero debt beats
any positive debt. `hint₁` says an optimum is strictly positive. Example C
proves `False` from the Version 3 hypotheses. Two further signs: Lean warns
that the hypotheses `hτ` and `hc` are never used, and weak convexity could
not give uniqueness in any case. Example D shows two different optima under
a weakly convex cost. Example G shows what the cost assumptions of Version 3
do imply: zero debt is the only optimum.
-/

namespace AuditKey

def value (VU τ : ℝ) (c : ℝ → ℝ) (D : ℝ) : ℝ := VU + τ * D - c D

/-- Example A. Version 1 definition, quadratic cost, tax rate of minus one.
The "optimal debt" is negative. -/
example : ∀ D' : ℝ, value 0 (-1) (fun D => D ^ 2) D' ≤ value 0 (-1) (fun D => D ^ 2) (-1 / 2) := by
  intro D'
  unfold value
  nlinarith [sq_nonneg (D' + 1 / 2)]

/-- Example B. Version 1 definition, zero distress cost, positive tax rate.
No debt level is optimal, because more debt is always better. -/
example (τ : ℝ) (hτ : 0 < τ) :
    ¬ ∃ D, ∀ D', value 0 τ (fun _ => 0) D' ≤ value 0 τ (fun _ => 0) D := by
  rintro ⟨D, h⟩
  have := h (D + 1)
  unfold value at this
  nlinarith

/-- The Version 3 notion of optimal debt. -/
def IsOptimalDebt (V : ℝ → ℝ) (Dbar D : ℝ) : Prop :=
  0 ≤ D ∧ D ≤ Dbar ∧ ∀ D', 0 ≤ D' → D' ≤ Dbar → V D' ≤ V D

/-- Example C. The Version 3 hypotheses are contradictory. The same
hypotheses would "prove" any conclusion at all. -/
example (VU τ Dbar : ℝ) (c : ℝ → ℝ) (hc0 : c 0 = 0)
    (hcost : ∀ D, 0 < D → τ * D < c D) (D₁ : ℝ)
    (h₁ : IsOptimalDebt (value VU τ c) Dbar D₁) (hint₁ : 0 < D₁) : False := by
  obtain ⟨_, a1, amax⟩ := h₁
  have ha := amax 0 le_rfl (by linarith)
  have ka := hcost D₁ hint₁
  unfold value at ha
  rw [hc0] at ha
  linarith

/-- Example D. With the weakly convex cost `c D = τ * D`, both zero debt and
the maximum debt are optimal. Weak convexity does not give uniqueness. -/
example (VU τ Dbar : ℝ) (hD : 0 ≤ Dbar) :
    IsOptimalDebt (value VU τ (fun D => τ * D)) Dbar 0 ∧
    IsOptimalDebt (value VU τ (fun D => τ * D)) Dbar Dbar := by
  unfold IsOptimalDebt value
  refine ⟨⟨le_rfl, hD, ?_⟩, ⟨hD, le_rfl, ?_⟩⟩
  · intro D' _ _; linarith
  · intro D' _ _; linarith

/-! ## Further examples -/

/-- Example E. Version 1 with a cost that satisfies its hypothesis. The cost
`exp D` is strictly convex in the sense of Version 1. -/
example : ∀ x y : ℝ, x ≠ y →
    Real.exp ((x + y) / 2) < (Real.exp x + Real.exp y) / 2 := by
  intro x y hxy
  have hx : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hy : Real.exp y = Real.exp (y / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hm : Real.exp ((x + y) / 2) = Real.exp (x / 2) * Real.exp (y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hab : Real.exp (x / 2) - Real.exp (y / 2) ≠ 0 := by
    intro h
    have h' : x / 2 = y / 2 := Real.exp_injective (sub_eq_zero.mp h)
    exact hxy (by linarith)
  have hsq : 0 < (Real.exp (x / 2) - Real.exp (y / 2)) ^ 2 := by positivity
  rw [hx, hy, hm]
  nlinarith

/-- With that cost and a zero tax rate, no debt level is optimal under the
Version 1 definition. A little less debt is always better. -/
example : ¬ ∃ D, ∀ D', value 0 0 Real.exp D' ≤ value 0 0 Real.exp D := by
  rintro ⟨D, h⟩
  have h1 := h (D - 1)
  unfold value at h1
  have h2 : Real.exp (D - 1) < Real.exp D := Real.exp_lt_exp.mpr (by linarith)
  linarith

/-- The same model on the range from zero to `Dbar`. Zero debt is optimal. -/
example (Dbar : ℝ) (hD : 0 ≤ Dbar) : IsOptimalDebt (value 0 0 Real.exp) Dbar 0 := by
  refine ⟨le_rfl, hD, ?_⟩
  intro D' h0 _
  unfold value
  have h2 : Real.exp 0 ≤ Real.exp D' := Real.exp_le_exp.mpr h0
  linarith

/-- Strict convexity on the feasible range, as in Version 2 and `Tradeoff.lean`. -/
def StrictlyConvexCost (c : ℝ → ℝ) (Dbar : ℝ) : Prop :=
  ∀ x y, 0 ≤ x → x ≤ Dbar → 0 ≤ y → y ≤ Dbar → x ≠ y →
    c ((x + y) / 2) < (c x + c y) / 2

/-- A cost that jumps at the upper limit of the range from zero to one. -/
noncomputable def jumpCost (D : ℝ) : ℝ := if D < 1 then D ^ 2 / 4 else 1

theorem jumpCost_of_lt {D : ℝ} (h : D < 1) : jumpCost D = D ^ 2 / 4 := by
  simp [jumpCost, h]

theorem jumpCost_of_ge {D : ℝ} (h : 1 ≤ D) : jumpCost D = 1 := by
  simp [jumpCost, not_lt.mpr h]

/-- Example F. The cost `jumpCost` is strictly convex on the range from zero
to one. It is not continuous there. -/
example : StrictlyConvexCost jumpCost 1 := by
  intro x y hx0 hx1 hy0 hy1 hxy
  have hmid : (x + y) / 2 < 1 := by
    rcases lt_or_gt_of_ne hxy with h | h <;> linarith
  have hsq : 0 < (x - y) ^ 2 := by
    have : x - y ≠ 0 := sub_ne_zero.mpr hxy
    positivity
  rw [jumpCost_of_lt hmid]
  rcases lt_or_ge x 1 with hx | hx <;> rcases lt_or_ge y 1 with hy | hy
  · rw [jumpCost_of_lt hx, jumpCost_of_lt hy]; nlinarith
  · rw [jumpCost_of_lt hx, jumpCost_of_ge hy]; nlinarith
  · rw [jumpCost_of_ge hx, jumpCost_of_lt hy]; nlinarith
  · exact absurd (by linarith : x = y) hxy

/-- With that cost and a tax rate of one half, no debt level between zero and
one is optimal. So the textbook claim fails without continuity. -/
example : ¬ ∃ D, IsOptimalDebt (value 0 (1 / 2) jumpCost) 1 D := by
  rintro ⟨D, h0, h1, hmax⟩
  rcases lt_or_ge D 1 with hlt | hge
  · have h := hmax ((D + 1) / 2) (by linarith) (by linarith)
    unfold value at h
    rw [jumpCost_of_lt (by linarith : (D + 1) / 2 < 1), jumpCost_of_lt hlt] at h
    nlinarith [mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hlt)]
  · have h := hmax 0 le_rfl (by norm_num)
    unfold value at h
    rw [jumpCost_of_lt (by norm_num : (0 : ℝ) < 1), jumpCost_of_ge hge] at h
    norm_num at h
    linarith

/-- Example G. Under the cost assumptions of Version 3, zero debt is optimal,
and it is the only optimal debt level. -/
example (VU τ Dbar : ℝ) (c : ℝ → ℝ) (hD : 0 ≤ Dbar) (hc0 : c 0 = 0)
    (hcost : ∀ D, 0 < D → τ * D < c D) :
    IsOptimalDebt (value VU τ c) Dbar 0 ∧
    ∀ D, IsOptimalDebt (value VU τ c) Dbar D → D = 0 := by
  constructor
  · refine ⟨le_rfl, hD, ?_⟩
    intro D' h0 _
    unfold value
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
    · have := hcost D' h
      rw [hc0]
      linarith
  · rintro D ⟨h0, _, hmax⟩
    by_contra hne
    have hpos : 0 < D := lt_of_le_of_ne h0 (Ne.symm hne)
    have h := hmax 0 le_rfl hD
    have k := hcost D hpos
    unfold value at h
    rw [hc0] at h
    linarith

end AuditKey
