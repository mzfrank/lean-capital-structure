import LeanFin.Leland
import LeanFin.Topkis

/-!
# Leland's optimal coupon as an instance of monotone comparative statics

With the default boundary (14), firm value as a function of a positive coupon `C` is
`V + (τ / r) (C - h · C (C / V) ^ X)`, equation (16). The term `C (C / V) ^ X` rises with `C`.
So a parameter that raises `h` makes a higher coupon relatively less attractive, and a parameter
that lowers `h` makes it more attractive. Bankruptcy costs raise `h`, and the tax rate lowers it.

The proofs below use only this structure. They do not use the closed form (21) for the optimal
coupon, and they apply to every maximizer.

For the tax rate the factor `τ / r` also changes with the parameter. Increasing differences can
fail under such a change, but single crossing survives it, which is why the argument is stated
in terms of single crossing.
-/

namespace LelandTopkis
open Real Leland Topkis

/-- Firm value as a function of the coupon, with bankruptcy costs as the parameter. -/
noncomputable def vAlpha (r s2 τ V : ℝ) (C α : ℝ) : ℝ := firmValue r s2 α τ C (VBstar r s2 τ C) V

/-- Firm value as a function of the coupon, with the tax rate as the parameter. -/
noncomputable def vTau (r s2 α V : ℝ) (C τ : ℝ) : ℝ := firmValue r s2 α τ C (VBstar r s2 τ C) V

lemma cost_term_strictMono {X V t t' : ℝ} (hX : 0 < X) (hV : 0 < V) (ht : 0 < t) (h : t < t') :
    t * (t / V) ^ X < t' * (t' / V) ^ X := by
  have h1 : (t / V) ^ X < (t' / V) ^ X :=
    rpow_lt_rpow (div_pos ht hV).le (div_lt_div_of_pos_right h hV) hX
  have h0 : 0 < (t / V) ^ X := rpow_pos_of_pos (div_pos ht hV) _
  nlinarith

lemma hh_strictMono_alpha {r s2 τ α₁ α₂ : ℝ} (hr : 0 < r) (hs : 0 < s2) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (h12 : α₁ < α₂) : hh r s2 α₁ τ < hh r s2 α₂ τ := by
  have hX := expo_pos hr hs
  have hm := mm_pos hr hs hτ1
  have : 0 < 1 - τ := by linarith
  have hd : α₁ * (1 - τ) * expo r s2 / τ < α₂ * (1 - τ) * expo r s2 / τ :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h12 this) hX) hτ0
  unfold hh
  exact mul_lt_mul_of_pos_right (by linarith) hm

lemma hh_strictAnti_tau {r s2 α τ₁ τ₂ : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (h0 : 0 < τ₁) (h12 : τ₁ < τ₂) (h1 : τ₂ < 1) : hh r s2 α τ₂ < hh r s2 α τ₁ := by
  have hX := expo_pos hr hs
  have hτ₂0 : 0 < τ₂ := by linarith
  have hm : mm r s2 τ₂ < mm r s2 τ₁ := by
    unfold mm
    apply div_lt_div_of_pos_right _ (by linarith)
    apply rpow_lt_rpow (div_pos (mul_pos (by linarith) hX) (by positivity)).le _ hX
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right (by linarith) hX
  have hf : α * (1 - τ₂) * expo r s2 / τ₂ ≤ α * (1 - τ₁) * expo r s2 / τ₁ := by
    have : (1 - τ₂) / τ₂ ≤ (1 - τ₁) / τ₁ := by rw [div_le_div_iff₀ hτ₂0 h0]; nlinarith
    have e : ∀ t, α * (1 - t) * expo r s2 / t = α * expo r s2 * ((1 - t) / t) := by intro t; ring
    rw [e, e]; exact mul_le_mul_of_nonneg_left this (mul_nonneg hα hX.le)
  have hpos : 0 < 1 + expo r s2 + α * (1 - τ₂) * expo r s2 / τ₂ := by
    have : 0 ≤ α * (1 - τ₂) * expo r s2 / τ₂ :=
      div_nonneg (mul_nonneg (mul_nonneg hα (by linarith)) hX.le) hτ₂0.le
    linarith
  unfold hh
  calc (1 + expo r s2 + α * (1 - τ₂) * expo r s2 / τ₂) * mm r s2 τ₂
      < (1 + expo r s2 + α * (1 - τ₂) * expo r s2 / τ₂) * mm r s2 τ₁ :=
        mul_lt_mul_of_pos_left hm hpos
    _ ≤ (1 + expo r s2 + α * (1 - τ₁) * expo r s2 / τ₁) * mm r s2 τ₁ :=
        mul_le_mul_of_nonneg_right (by linarith) (mm_pos hr hs (by linarith)).le

/-- Equation (16) rewritten so that the coupon enters through `C` and `C (C / V) ^ X`. -/
lemma firmValue_form {r s2 α τ C V : ℝ} (hr : 0 < r) (hs : 0 < s2) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hC : 0 < C) (hV : 0 < V) :
    firmValue r s2 α τ C (VBstar r s2 τ C) V =
      V + τ / r * (C - hh r s2 α τ * (C * (C / V) ^ expo r s2)) := by
  rw [firmValue_at_VBstar hr hs hτ0 hτ1 hC hV]; ring

/-- Bankruptcy costs make a higher coupon relatively less attractive. -/
theorem vAlpha_singleCrossingRev {r s2 τ V : ℝ} (hr : 0 < r) (hs : 0 < s2) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hV : 0 < V) :
    StrictSingleCrossingRevOn (vAlpha r s2 τ V) (Set.Ioi 0) (Set.Ici 0) := by
  intro C hC C' hC' α hα α' hα' hlt hθ hle
  have hX := expo_pos hr hs
  have hP := cost_term_strictMono hX hV hC hlt
  have hh' := hh_strictMono_alpha (α₁ := α') (α₂ := α) hr hs hτ0 hτ1 hθ
  have hk : 0 < τ / r := div_pos hτ0 hr
  unfold vAlpha at *
  rw [firmValue_form hr hs hτ0 hτ1 hC hV, firmValue_form hr hs hτ0 hτ1 hC' hV] at hle ⊢
  have hle' : 0 ≤ (C' - hh r s2 α τ * (C' * (C' / V) ^ expo r s2)) -
      (C - hh r s2 α τ * (C * (C / V) ^ expo r s2)) := by
    by_contra hneg; replace hneg := not_le.mp hneg
    have := mul_lt_mul_of_pos_left hneg hk; nlinarith
  have hgain : 0 < (C' - hh r s2 α' τ * (C' * (C' / V) ^ expo r s2)) -
      (C - hh r s2 α' τ * (C * (C / V) ^ expo r s2)) := by
    nlinarith [mul_lt_mul_of_pos_right hh' (sub_pos.mpr hP)]
  nlinarith [mul_pos hk hgain]

/-- Table II, row C*, column α, as an instance: every value maximizing coupon is lower when
bankruptcy costs are higher. -/
theorem coupon_decreasing_in_alpha {r s2 τ V α₁ α₂ C₁ C₂ : ℝ} (hr : 0 < r) (hs : 0 < s2)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) (h0 : 0 ≤ α₁) (h : α₁ < α₂)
    (h₁ : IsArgmax (vAlpha r s2 τ V) (Set.Ioi 0) α₁ C₁)
    (h₂ : IsArgmax (vAlpha r s2 τ V) (Set.Ioi 0) α₂ C₂) : C₂ ≤ C₁ :=
  argmax_anti_on (vAlpha_singleCrossingRev hr hs hτ0 hτ1 hV) h0 (le_trans h0 h.le) h h₁ h₂

/-- The tax rate makes a higher coupon relatively more attractive, even though it also scales
the whole objective. -/
theorem vTau_singleCrossing {r s2 α V : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hV : 0 < V) :
    StrictSingleCrossingOn (vTau r s2 α V) (Set.Ioi 0) (Set.Ioo 0 1) := by
  intro C hC C' hC' τ hτ τ' hτ' hlt hθ hle
  have hX := expo_pos hr hs
  have hP := cost_term_strictMono hX hV hC hlt
  have hh' := hh_strictAnti_tau hr hs hα hτ.1 hθ hτ'.2
  have hk : 0 < τ / r := div_pos hτ.1 hr
  have hk' : 0 < τ' / r := div_pos hτ'.1 hr
  unfold vTau at *
  rw [firmValue_form hr hs hτ.1 hτ.2 hC hV, firmValue_form hr hs hτ.1 hτ.2 hC' hV] at hle
  rw [firmValue_form hr hs hτ'.1 hτ'.2 hC hV, firmValue_form hr hs hτ'.1 hτ'.2 hC' hV]
  have hle' : 0 ≤ (C' - hh r s2 α τ * (C' * (C' / V) ^ expo r s2)) -
      (C - hh r s2 α τ * (C * (C / V) ^ expo r s2)) := by
    by_contra hneg; replace hneg := not_le.mp hneg
    have := mul_lt_mul_of_pos_left hneg hk; nlinarith
  have hgain : 0 < (C' - hh r s2 α τ' * (C' * (C' / V) ^ expo r s2)) -
      (C - hh r s2 α τ' * (C * (C / V) ^ expo r s2)) := by
    nlinarith [mul_lt_mul_of_pos_right hh' (sub_pos.mpr hP)]
  nlinarith [mul_pos hk' hgain]

/-- Table II, row C*, column τ, as an instance: every value maximizing coupon is higher when
the tax rate is higher. -/
theorem coupon_increasing_in_tau {r s2 α V τ₁ τ₂ C₁ C₂ : ℝ} (hr : 0 < r) (hs : 0 < s2)
    (hα : 0 ≤ α) (hV : 0 < V) (h0 : 0 < τ₁) (h : τ₁ < τ₂) (h1 : τ₂ < 1)
    (h₁ : IsArgmax (vTau r s2 α V) (Set.Ioi 0) τ₁ C₁)
    (h₂ : IsArgmax (vTau r s2 α V) (Set.Ioi 0) τ₂ C₂) : C₁ ≤ C₂ :=
  argmax_mono_on (vTau_singleCrossing hr hs hα hV) ⟨h0, by linarith⟩ ⟨by linarith, h1⟩ h h₁ h₂

end LelandTopkis

#print axioms LelandTopkis.coupon_decreasing_in_alpha
#print axioms LelandTopkis.coupon_increasing_in_tau
