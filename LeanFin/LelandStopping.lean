import LeanFin.LelandUnique
import LeanFin.LelandBook

/-!
# Leland (1994): the default boundary and the conditions for optimal stopping

Equity holders choose when to default. Leland shows that the boundary (14) is the best constant
boundary, and `equity_le_at_VBstar` in `Leland.lean` proves that. Whether it is the best policy
among all default times is an optimal stopping problem. The standard proof has two halves.

The first half is a general theorem of stochastic control, usually called a verification
theorem. It says that a candidate value function is the value of the stopping problem when it
satisfies a list of conditions. That theorem needs Itô's formula and optional stopping in
continuous time. It is not in Mathlib and is not proved here.

The second half is the list of conditions, which is calculus. This file proves that Leland's
equity value, set to zero at and below his boundary, satisfies them. The candidate is
`equityStopped`.

1. It is never negative (`equityStopped_nonneg`). Stopping is worth zero, so the candidate is at
   least the value of stopping at once.
2. It is zero at and below the boundary (`equityStopped_of_le`).
3. It has a continuous first derivative at every positive asset value, including at the boundary
   (`equityStopped_hasDerivAt`, `equityStopped'_continuousOn`). This is smooth pasting.
4. The derivative lies between zero and one (`equityStopped'_nonneg`, `equityStopped'_le_one`).
5. Above the boundary it solves the valuation equation (3) with flow `-(1 - τ) C`
   (`equityStopped_solves_ode`).
6. Below the boundary the same expression is strictly negative
   (`equityStopped_below`). Continuing to pay the coupon there has negative value.

`equity_verification_conditions` collects the six.

What this file does **not** prove: that these conditions imply optimality among all default
times. That is the general theorem.
-/

set_option linter.deprecated false

namespace Leland
open Real Set Filter Topology

section
variable {r s2 τ C V : ℝ}

/-- Leland's equity value, set to zero at and below the default boundary (14). -/
noncomputable def equityStopped (r s2 τ C V : ℝ) : ℝ :=
  if V ≤ VBstar r s2 τ C then 0 else equity r s2 τ C (VBstar r s2 τ C) V

/-- Its derivative in asset value. -/
noncomputable def equityStopped' (r s2 τ C V : ℝ) : ℝ :=
  if V ≤ VBstar r s2 τ C then 0 else 1 - (V / VBstar r s2 τ C) ^ (-expo r s2 - 1)

/-- Its second derivative above the boundary. -/
noncomputable def equityStopped'' (r s2 τ C V : ℝ) : ℝ :=
  gen2 ((1 - τ) * C / r - VBstar r s2 τ C) (VBstar r s2 τ C) (expo r s2) V

theorem equityStopped_of_le (h : V ≤ VBstar r s2 τ C) : equityStopped r s2 τ C V = 0 := by
  unfold equityStopped; rw [if_pos h]

theorem equityStopped_of_gt (h : VBstar r s2 τ C < V) :
    equityStopped r s2 τ C V = equity r s2 τ C (VBstar r s2 τ C) V := by
  unfold equityStopped; rw [if_neg (not_le.mpr h)]

/-- Condition 1: the candidate is never negative. -/
theorem equityStopped_nonneg (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) (hV : 0 < V) :
    0 ≤ equityStopped r s2 τ C V := by
  unfold equityStopped
  split_ifs
  · exact le_rfl
  · exact equity_nonneg hr hs hτ hC hV

lemma equity_at_VBstar_eq_zero (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) :
    equity r s2 τ C (VBstar r s2 τ C) (VBstar r s2 τ C) = 0 :=
  equity_at_default r s2 τ C _ (VBstar_pos hr hs hτ hC)

/-- Condition 3: the candidate is differentiable at every positive asset value, with the stated
derivative. At the boundary this is smooth pasting. -/
theorem equityStopped_hasDerivAt (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C)
    (hV : 0 < V) :
    HasDerivAt (equityStopped r s2 τ C) (equityStopped' r s2 τ C V) V := by
  have hB : 0 < VBstar r s2 τ C := VBstar_pos hr hs hτ hC
  rcases lt_trichotomy V (VBstar r s2 τ C) with h | h | h
  · -- below the boundary the candidate is zero near V
    have hev : equityStopped r s2 τ C =ᶠ[𝓝 V] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with x hx
      exact equityStopped_of_le (le_of_lt hx)
    have hd : equityStopped' r s2 τ C V = 0 := by unfold equityStopped'; rw [if_pos h.le]
    rw [hd]
    exact (hasDerivAt_const V (0 : ℝ)).congr_of_eventuallyEq hev
  · -- at the boundary: zero from the left, smooth pasting from the right
    subst h
    have hd : equityStopped' r s2 τ C (VBstar r s2 τ C) = 0 := by
      unfold equityStopped'; rw [if_pos le_rfl]
    rw [hd]
    have hleft : HasDerivWithinAt (equityStopped r s2 τ C) 0 (Iic (VBstar r s2 τ C))
        (VBstar r s2 τ C) := by
      refine (hasDerivWithinAt_const (VBstar r s2 τ C) (Iic (VBstar r s2 τ C)) (0 : ℝ)).congr
        (fun x hx => equityStopped_of_le hx) (equityStopped_of_le le_rfl)
    have hright : HasDerivWithinAt (equityStopped r s2 τ C) 0 (Ici (VBstar r s2 τ C))
        (VBstar r s2 τ C) := by
      refine (equity_smooth_pasting hr hs hτ hC).hasDerivWithinAt.congr (fun x hx => ?_) ?_
      · rcases (mem_Ici.mp hx).eq_or_lt with h' | h'
        · rw [← h', equityStopped_of_le le_rfl, equity_at_VBstar_eq_zero hr hs hτ hC]
        · exact equityStopped_of_gt h'
      · rw [equityStopped_of_le le_rfl, equity_at_VBstar_eq_zero hr hs hτ hC]
    have := hleft.union hright
    rw [Iic_union_Ici] at this
    exact this.hasDerivAt univ_mem
  · -- above the boundary the candidate is Leland's equity near V
    have hev : equityStopped r s2 τ C =ᶠ[𝓝 V] equity r s2 τ C (VBstar r s2 τ C) := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      exact equityStopped_of_gt hx
    have hd : equityStopped' r s2 τ C V = 1 - (V / VBstar r s2 τ C) ^ (-expo r s2 - 1) := by
      unfold equityStopped'; rw [if_neg (not_le.mpr h)]
    rw [hd]
    exact (equity_deriv hr hs hτ hC hV).congr_of_eventuallyEq hev

/-- The derivative is the positive part of `1 - (V/VB)^(-X-1)`. -/
lemma equityStopped'_eq_max (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) (hV : 0 < V) :
    equityStopped' r s2 τ C V = max (1 - (V / VBstar r s2 τ C) ^ (-expo r s2 - 1)) 0 := by
  have hB : 0 < VBstar r s2 τ C := VBstar_pos hr hs hτ hC
  have hX := expo_pos hr hs
  unfold equityStopped'
  split_ifs with h
  · have h1 : V / VBstar r s2 τ C ≤ 1 := (div_le_one hB).mpr h
    have h2 : 1 ≤ (V / VBstar r s2 τ C) ^ (-expo r s2 - 1) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hV hB) h1 (by linarith)
    rw [max_eq_right (by linarith)]
  · have h1 : 1 < V / VBstar r s2 τ C := (one_lt_div hB).mpr (not_le.mp h)
    have h2 : (V / VBstar r s2 τ C) ^ (-expo r s2 - 1) < 1 :=
      rpow_lt_one_of_one_lt_of_neg h1 (by linarith)
    rw [max_eq_left (by linarith)]

/-- Condition 3, continued: the derivative is continuous on positive asset values. -/
theorem equityStopped'_continuousOn (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) :
    ContinuousOn (equityStopped' r s2 τ C) (Ioi 0) := by
  have hB : 0 < VBstar r s2 τ C := VBstar_pos hr hs hτ hC
  have hg : ContinuousOn
      (fun V : ℝ => max (1 - (V / VBstar r s2 τ C) ^ (-expo r s2 - 1)) 0) (Ioi 0) := by
    intro x hx
    have hx0 : x / VBstar r s2 τ C ≠ 0 := (div_pos hx hB).ne'
    have h1 : ContinuousAt (fun V : ℝ => 1 - (V / VBstar r s2 τ C) ^ (-expo r s2 - 1)) x :=
      continuousAt_const.sub ((continuousAt_id.div_const _).rpow_const (Or.inl hx0))
    have h2 : ContinuousAt
        (fun V : ℝ => max (1 - (V / VBstar r s2 τ C) ^ (-expo r s2 - 1)) 0) x :=
      Filter.Tendsto.max h1 (continuousAt_const (y := (0 : ℝ)))
    exact h2.continuousWithinAt
  exact hg.congr (fun x hx => equityStopped'_eq_max hr hs hτ hC hx)

/-- Condition 4: the derivative is not negative. -/
theorem equityStopped'_nonneg (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) (hV : 0 < V) :
    0 ≤ equityStopped' r s2 τ C V := by
  rw [equityStopped'_eq_max hr hs hτ hC hV]; exact le_max_right _ _

/-- Condition 4: the derivative is at most one. -/
theorem equityStopped'_le_one (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) (hV : 0 < V) :
    equityStopped' r s2 τ C V ≤ 1 := by
  have hB : 0 < VBstar r s2 τ C := VBstar_pos hr hs hτ hC
  rw [equityStopped'_eq_max hr hs hτ hC hV]
  apply max_le _ zero_le_one
  have := rpow_nonneg (div_pos hV hB).le (-expo r s2 - 1)
  linarith

/-- Condition 5: above the boundary the candidate solves the valuation equation. -/
theorem equityStopped_solves_ode (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C)
    (hV : VBstar r s2 τ C < V) :
    HasDerivAt (equityStopped' r s2 τ C) (equityStopped'' r s2 τ C V) V ∧
      s2 / 2 * V ^ 2 * equityStopped'' r s2 τ C V + r * V * equityStopped' r s2 τ C V
        - r * equityStopped r s2 τ C V - (1 - τ) * C = 0 := by
  have hB : 0 < VBstar r s2 τ C := VBstar_pos hr hs hτ hC
  have hV0 : 0 < V := hB.trans hV
  -- the derivative above the boundary is `gen1`
  have hg1 : ∀ x, VBstar r s2 τ C < x → equityStopped' r s2 τ C x
      = gen1 1 ((1 - τ) * C / r - VBstar r s2 τ C) (VBstar r s2 τ C) (expo r s2) x := by
    intro x hx
    have hx0 : 0 < x := hB.trans hx
    have hf : equity r s2 τ C (VBstar r s2 τ C)
        = gen (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VBstar r s2 τ C) (VBstar r s2 τ C)
            (expo r s2) := by
      funext v; unfold equity gen; ring
    have h1 := equity_deriv hr hs hτ hC hx0
    have h2 := gen_hasDerivAt (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VBstar r s2 τ C)
      (expo r s2) hB hx0
    rw [← hf] at h2
    have hd : equityStopped' r s2 τ C x = 1 - (x / VBstar r s2 τ C) ^ (-expo r s2 - 1) := by
      unfold equityStopped'; rw [if_neg (not_le.mpr hx)]
    rw [hd]
    exact h1.unique h2
  have hev : equityStopped' r s2 τ C =ᶠ[𝓝 V]
      gen1 1 ((1 - τ) * C / r - VBstar r s2 τ C) (VBstar r s2 τ C) (expo r s2) := by
    filter_upwards [Ioi_mem_nhds hV] with x hx
    exact hg1 x hx
  refine ⟨(gen1_hasDerivAt 1 ((1 - τ) * C / r - VBstar r s2 τ C) (expo r s2) hB
    hV0).congr_of_eventuallyEq hev, ?_⟩
  have hode := gen_solves_ode (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VBstar r s2 τ C)
    (r := r) hs hB hV0
  have hf : equity r s2 τ C (VBstar r s2 τ C) V
      = gen (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VBstar r s2 τ C) (VBstar r s2 τ C)
          (expo r s2) V := by
    unfold equity gen; ring
  have e : r * -((1 - τ) * C / r) = -((1 - τ) * C) := by field_simp
  rw [equityStopped_of_gt hV, hg1 V hV, hf]
  unfold equityStopped''
  rw [e] at hode
  linarith

/-- Condition 6: below the boundary the candidate is zero with zero derivatives, and the
expression in the valuation equation is strictly negative. -/
theorem equityStopped_below (hτ : τ < 1) (hC : 0 < C)
    (hV : V < VBstar r s2 τ C) :
    HasDerivAt (equityStopped' r s2 τ C) 0 V ∧
      s2 / 2 * V ^ 2 * 0 + r * V * equityStopped' r s2 τ C V
        - r * equityStopped r s2 τ C V - (1 - τ) * C < 0 := by
  have hev : equityStopped' r s2 τ C =ᶠ[𝓝 V] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hV] with x hx
    unfold equityStopped'; rw [if_pos (le_of_lt hx)]
  have hd : equityStopped' r s2 τ C V = 0 := by unfold equityStopped'; rw [if_pos hV.le]
  refine ⟨(hasDerivAt_const V (0 : ℝ)).congr_of_eventuallyEq hev, ?_⟩
  rw [hd, equityStopped_of_le hV.le]
  have : 0 < (1 - τ) * C := mul_pos (by linarith) hC
  linarith

/-- **The conditions of the verification argument.** Leland's equity value, set to zero at and
below his default boundary, satisfies each condition under which the standard verification
argument concludes that the boundary is optimal among all default times. The argument itself is
not proved here. -/
theorem equity_verification_conditions (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) :
    (∀ V, 0 < V → 0 ≤ equityStopped r s2 τ C V) ∧
    (∀ V, V ≤ VBstar r s2 τ C → equityStopped r s2 τ C V = 0) ∧
    (∀ V, 0 < V → HasDerivAt (equityStopped r s2 τ C) (equityStopped' r s2 τ C V) V) ∧
    ContinuousOn (equityStopped' r s2 τ C) (Ioi 0) ∧
    (∀ V, 0 < V → 0 ≤ equityStopped' r s2 τ C V ∧ equityStopped' r s2 τ C V ≤ 1) ∧
    (∀ V, VBstar r s2 τ C < V →
      HasDerivAt (equityStopped' r s2 τ C) (equityStopped'' r s2 τ C V) V ∧
      s2 / 2 * V ^ 2 * equityStopped'' r s2 τ C V + r * V * equityStopped' r s2 τ C V
        - r * equityStopped r s2 τ C V - (1 - τ) * C = 0) ∧
    (∀ V, V < VBstar r s2 τ C →
      HasDerivAt (equityStopped' r s2 τ C) 0 V ∧
      s2 / 2 * V ^ 2 * 0 + r * V * equityStopped' r s2 τ C V
        - r * equityStopped r s2 τ C V - (1 - τ) * C < 0) :=
  ⟨fun _ hV => equityStopped_nonneg hr hs hτ hC hV,
   fun _ hV => equityStopped_of_le hV,
   fun _ hV => equityStopped_hasDerivAt hr hs hτ hC hV,
   equityStopped'_continuousOn hr hs hτ hC,
   fun _ hV => ⟨equityStopped'_nonneg hr hs hτ hC hV, equityStopped'_le_one hr hs hτ hC hV⟩,
   fun _ hV => equityStopped_solves_ode hr hs hτ hC hV,
   fun _ hV => equityStopped_below hτ hC hV⟩

end

end Leland
