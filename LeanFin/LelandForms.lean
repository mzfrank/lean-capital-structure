import LeanFin.LelandSpread

/-!
# Leland (1994): closed forms at the optimum and their monotonicity

This file collects the tools for the remaining entries of Leland's Table II. At the optimum every
quantity is a function of three numbers: `X = 2r/σ²`, `b = 1 + α(1-τ)/τ` and `τ`. The term that
is not rational is `φ(b, X) = (1 + bX)^(-1/X)`.

Two facts about `φ` do most of the work.

* `phi_ratio`. When `b` rises from `b₁` to `b₂`, `φ` falls by at least the factor
  `(1 + b₂X) / (1 + b₂X + (b₂ - b₁))`. This turns every comparison in `b` into algebra.
* `phi_mul_lt`. `φ (1 + b + bX) < 1 + bX`. This says that equity is worth something at the optimum.

The third tool is the derivative in `X` of the equity term, `logG_strictMonoOn`.
-/

namespace Leland
open Real

section core
variable {b b₁ b₂ τ τ₁ τ₂ X : ℝ}

lemma psi_pos (hb : 0 < b) (hX : 0 < X) : 0 < psi b X := by
  unfold psi
  exact div_pos (log_pos (by nlinarith [mul_pos hb hX])) hX

lemma phi_lt_one (hb : 0 < b) (hX : 0 < X) : phi b X < 1 := by
  rw [phi_eq_exp hb hX, ← exp_zero]
  exact exp_lt_exp.mpr (by linarith [psi_pos hb hX])

lemma exp_neg_mul_le (z : ℝ) : exp (-z) * (1 + z) ≤ 1 := by
  calc exp (-z) * (1 + z) ≤ exp (-z) * exp z := by
        gcongr; linarith [add_one_le_exp z]
    _ = 1 := by rw [← exp_add]; simp

lemma exp_neg_mul_lt {z : ℝ} (hz : z ≠ 0) : exp (-z) * (1 + z) < 1 := by
  calc exp (-z) * (1 + z) < exp (-z) * exp z := by
        gcongr; linarith [add_one_lt_exp hz]
    _ = 1 := by rw [← exp_add]; simp

/-- **How fast `φ` falls in `b`.** -/
lemma phi_ratio (hb : 0 < b₁) (h12 : b₁ < b₂) (hX : 0 < X) :
    phi b₂ X * (1 + b₂ * X + (b₂ - b₁)) ≤ phi b₁ X * (1 + b₂ * X) := by
  have hb2 : 0 < b₂ := hb.trans h12
  have h1 : 0 < 1 + b₁ * X := by positivity
  have h2 : 0 < 1 + b₂ * X := by positivity
  obtain ⟨z, hz⟩ : ∃ z, z = (b₂ - b₁) / (1 + b₂ * X) := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; exact div_pos (by linarith) h2
  have hlog : (b₂ - b₁) * X / (1 + b₂ * X) ≤ log (1 + b₂ * X) - log (1 + b₁ * X) := by
    rw [← log_div h2.ne' h1.ne']
    have := one_sub_inv_le_log_of_pos (div_pos h2 h1)
    have e : 1 - ((1 + b₂ * X) / (1 + b₁ * X))⁻¹ = (b₂ - b₁) * X / (1 + b₂ * X) := by
      field_simp; ring
    linarith
  have hpsi : psi b₁ X + z ≤ psi b₂ X := by
    unfold psi
    have e : z = ((b₂ - b₁) * X / (1 + b₂ * X)) / X := by rw [hz]; field_simp
    rw [e, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hX.le
  rw [phi_eq_exp hb2 hX, phi_eq_exp hb hX]
  have hexp : exp (-psi b₂ X) ≤ exp (-psi b₁ X) * exp (-z) := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have e : 1 + b₂ * X + (b₂ - b₁) = (1 + b₂ * X) * (1 + z) := by rw [hz]; field_simp
  rw [e]
  have hz1 := exp_neg_mul_le z
  have hp := exp_pos (-psi b₁ X)
  calc exp (-psi b₂ X) * ((1 + b₂ * X) * (1 + z))
      ≤ exp (-psi b₁ X) * exp (-z) * ((1 + b₂ * X) * (1 + z)) := by gcongr
    _ = exp (-psi b₁ X) * (1 + b₂ * X) * (exp (-z) * (1 + z)) := by ring
    _ ≤ exp (-psi b₁ X) * (1 + b₂ * X) * 1 := by gcongr
    _ = exp (-psi b₁ X) * (1 + b₂ * X) := by ring

/-- **Equity is worth something at the optimum.** -/
lemma phi_mul_lt (hb : 0 < b) (hX : 0 < X) : phi b X * (1 + b + b * X) < 1 + b * X := by
  have h1 : 0 < 1 + b * X := by positivity
  obtain ⟨z, hz⟩ : ∃ z, z = b / (1 + b * X) := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hlog : b * X / (1 + b * X) ≤ log (1 + b * X) := by
    have := one_sub_inv_le_log_of_pos h1
    have e : 1 - (1 + b * X)⁻¹ = b * X / (1 + b * X) := by field_simp; ring
    linarith
  have hpsi : z ≤ psi b X := by
    unfold psi
    have e : z = (b * X / (1 + b * X)) / X := by rw [hz]; field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hlog hX.le
  have hφ : phi b X ≤ exp (-z) := by
    rw [phi_eq_exp hb hX]; exact exp_le_exp.mpr (by linarith)
  have e : 1 + b + b * X = (1 + b * X) * (1 + z) := by rw [hz]; field_simp; ring
  rw [e]
  have hz1 := exp_neg_mul_lt hz0.ne'
  have hz2 : 0 < 1 + z := by linarith
  calc phi b X * ((1 + b * X) * (1 + z)) ≤ exp (-z) * ((1 + b * X) * (1 + z)) := by gcongr
    _ = (1 + b * X) * (exp (-z) * (1 + z)) := by ring
    _ < (1 + b * X) * 1 := by gcongr
    _ = 1 + b * X := by ring

/-! ### The closed forms -/

/-- Optimal debt per unit of asset value. -/
noncomputable def Dform (b τ X : ℝ) : ℝ :=
  phi b X * (1 + (1 - τ) * b + b * X) / ((1 - τ) * (1 + b * X))

/-- One minus optimal equity per unit of asset value. -/
noncomputable def Gform (b X : ℝ) : ℝ := phi b X * (1 + b + b * X) / (1 + b * X)

/-- The yield at the optimum, per unit of `r + σ²/2`. -/
noncomputable def Yform (b τ X : ℝ) : ℝ := (1 + b * X) / (1 + (1 - τ) * b + b * X)

/-! ### Comparisons in `b`, which give the bankruptcy cost column -/

theorem Dform_strictAnti_b (hb : 0 < b₁) (h12 : b₁ < b₂) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hX : 0 < X) : Dform b₂ τ X < Dform b₁ τ X := by
  have hb2 : 0 < b₂ := hb.trans h12
  have h1t : 0 < 1 - τ := by linarith
  have key := phi_ratio hb h12 hX
  have hφ2 := phi_pos hb2 hX
  have hN1 : 0 < 1 + (1 - τ) * b₁ + b₁ * X := by positivity
  have hrat : (1 + (1 - τ) * b₂ + b₂ * X) * (1 + b₁ * X)
      < (1 + (1 - τ) * b₁ + b₁ * X) * (1 + b₂ * X + (b₂ - b₁)) := by
    have e : (1 + (1 - τ) * b₁ + b₁ * X) * (1 + b₂ * X + (b₂ - b₁))
        - (1 + (1 - τ) * b₂ + b₂ * X) * (1 + b₁ * X)
        = (b₂ - b₁) * (τ + b₁ * (1 - τ + X)) := by ring
    have : 0 < (b₂ - b₁) * (τ + b₁ * (1 - τ + X)) := by
      apply mul_pos (by linarith); positivity
    linarith
  have ha := mul_lt_mul_of_pos_left hrat hφ2
  have hb' := mul_le_mul_of_nonneg_left key hN1.le
  have h : phi b₂ X * (1 + (1 - τ) * b₂ + b₂ * X) * (1 + b₁ * X)
      < phi b₁ X * (1 + (1 - τ) * b₁ + b₁ * X) * (1 + b₂ * X) := by nlinarith
  unfold Dform
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_lt_mul_of_pos_left h h1t]

theorem Gform_strictAnti_b (hb : 0 < b₁) (h12 : b₁ < b₂) (hX : 0 < X) :
    Gform b₂ X < Gform b₁ X := by
  have hb2 : 0 < b₂ := hb.trans h12
  have key := phi_ratio hb h12 hX
  have hφ2 := phi_pos hb2 hX
  have hN1 : 0 < 1 + b₁ + b₁ * X := by positivity
  have hrat : (1 + b₂ + b₂ * X) * (1 + b₁ * X) < (1 + b₁ + b₁ * X) * (1 + b₂ * X + (b₂ - b₁)) := by
    have e : (1 + b₁ + b₁ * X) * (1 + b₂ * X + (b₂ - b₁)) - (1 + b₂ + b₂ * X) * (1 + b₁ * X)
        = (b₂ - b₁) * (1 + X) * b₁ := by ring
    have : 0 < (b₂ - b₁) * (1 + X) * b₁ := by
      have : 0 < b₂ - b₁ := by linarith
      positivity
    linarith
  have ha := mul_lt_mul_of_pos_left hrat hφ2
  have hb' := mul_le_mul_of_nonneg_left key hN1.le
  unfold Gform
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem Lform_strictAnti_b (hb : 0 < b₁) (h12 : b₁ < b₂) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hX : 0 < X) : Lform b₂ τ X < Lform b₁ τ X := by
  have hb2 : 0 < b₂ := hb.trans h12
  have h1t : 0 < 1 - τ := by linarith
  have key := phi_ratio hb h12 hX
  have hφ1 := phi_pos hb hX
  have hφ2 := phi_pos hb2 hX
  have hφ1' := phi_lt_one hb hX
  have hδ : 0 < b₂ - b₁ := by linarith
  have hN1 : 0 < 1 + (1 - τ) * b₁ + b₁ * X := by positivity
  unfold Lform
  generalize phi b₁ X = p₁ at *
  generalize phi b₂ X = p₂ at *
  have hw1 : 0 < 1 - τ + τ * p₁ := by positivity
  have hw2 : 0 < 1 - τ + τ * p₂ := by positivity
  -- the debt comparison, with its slack
  have hA : p₂ * ((1 + (1 - τ) * b₂ + b₂ * X) * (1 + b₁ * X) + (b₂ - b₁) * (τ + b₁ * (1 - τ + X)))
      ≤ p₁ * (1 + (1 - τ) * b₁ + b₁ * X) * (1 + b₂ * X) := by
    have := mul_le_mul_of_nonneg_left key hN1.le
    have e : (1 + (1 - τ) * b₂ + b₂ * X) * (1 + b₁ * X) + (b₂ - b₁) * (τ + b₁ * (1 - τ + X))
        = (1 + (1 - τ) * b₁ + b₁ * X) * (1 + b₂ * X + (b₂ - b₁)) := by ring
    rw [e]; nlinarith
  have h3 : 0 < (1 - τ) * p₂ * (b₂ - b₁) * (τ + b₁ * (1 - τ + X) - τ * p₁) := by
    have : 0 < τ + b₁ * (1 - τ + X) - τ * p₁ := by
      have : 0 < b₁ * (1 - τ + X) := by positivity
      nlinarith
    positivity
  have hA' := mul_le_mul_of_nonneg_left hA h1t.le
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : p₁ * (1 + (1 - τ) * b₁ + b₁ * X) * ((1 + b₂ * X) * (1 - τ + τ * p₂))
      - p₂ * (1 + (1 - τ) * b₂ + b₂ * X) * ((1 + b₁ * X) * (1 - τ + τ * p₁))
      = ((1 - τ) * (p₁ * (1 + (1 - τ) * b₁ + b₁ * X) * (1 + b₂ * X))
          - (1 - τ) * (p₂ * ((1 + (1 - τ) * b₂ + b₂ * X) * (1 + b₁ * X)
              + (b₂ - b₁) * (τ + b₁ * (1 - τ + X)))))
        + (1 - τ) * p₂ * (b₂ - b₁) * (τ + b₁ * (1 - τ + X) - τ * p₁) := by ring
  linarith

theorem Yform_strictAnti_b (hb : 0 < b₁) (h12 : b₁ < b₂) (hτ1 : τ < 1) (hX : 0 < X) :
    Yform b₂ τ X < Yform b₁ τ X := by
  have hb2 : 0 < b₂ := hb.trans h12
  have h1t : 0 < 1 - τ := by linarith
  unfold Yform
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (sub_pos.mpr h12) h1t]

/-! ### Comparisons in `τ` with `b` held fixed -/

theorem Dform_strictMono_tau (hb : 0 < b) (h12 : τ₁ < τ₂) (h2 : τ₂ < 1) (hX : 0 < X) :
    Dform b τ₁ X < Dform b τ₂ X := by
  have h1 : 0 < 1 - τ₁ := by linarith
  have h2' : 0 < 1 - τ₂ := by linarith
  have hφ := phi_pos hb hX
  have hy : 0 < 1 + b * X := by positivity
  unfold Dform
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : phi b X * (1 + (1 - τ₂) * b + b * X) * ((1 - τ₁) * (1 + b * X))
      - phi b X * (1 + (1 - τ₁) * b + b * X) * ((1 - τ₂) * (1 + b * X))
      = phi b X * (1 + b * X) * ((1 + b * X) * (τ₂ - τ₁)) := by ring
  have : 0 < phi b X * (1 + b * X) * ((1 + b * X) * (τ₂ - τ₁)) := by
    have : 0 < τ₂ - τ₁ := by linarith
    positivity
  linarith

theorem Lform_strictMono_tau (hb : 0 < b) (h0 : 0 < τ₁) (h12 : τ₁ < τ₂) (h2 : τ₂ < 1)
    (hX : 0 < X) : Lform b τ₁ X < Lform b τ₂ X := by
  have h1 : 0 < 1 - τ₁ := by linarith
  have h2' : 0 < 1 - τ₂ := by linarith
  have h0' : 0 < τ₂ := h0.trans h12
  have hφ := phi_pos hb hX
  have hkey := phi_mul_lt hb hX
  have hy : 0 < 1 + b * X := by positivity
  unfold Lform
  generalize phi b X = p at *
  have hw1 : 0 < 1 - τ₁ + τ₁ * p := by positivity
  have hw2 : 0 < 1 - τ₂ + τ₂ * p := by positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : p * (1 + (1 - τ₂) * b + b * X) * ((1 + b * X) * (1 - τ₁ + τ₁ * p))
      - p * (1 + (1 - τ₁) * b + b * X) * ((1 + b * X) * (1 - τ₂ + τ₂ * p))
      = p * (1 + b * X) * ((τ₂ - τ₁) * (1 + b * X - p * (1 + b + b * X))) := by ring
  have : 0 < p * (1 + b * X) * ((τ₂ - τ₁) * (1 + b * X - p * (1 + b + b * X))) := by
    have h3 : 0 < τ₂ - τ₁ := by linarith
    have h4 : 0 < 1 + b * X - p * (1 + b + b * X) := by linarith
    positivity
  linarith

/-- The yield ratio rises with the tax rate even when `b` falls with it. -/
theorem Yform_lt_of_tau (hb₂ : 0 < b₂) (hb : b₂ ≤ b₁) (h12 : τ₁ < τ₂) (h2 : τ₂ < 1) (hX : 0 < X) :
    Yform b₁ τ₁ X < Yform b₂ τ₂ X := by
  have hb1 : 0 < b₁ := lt_of_lt_of_le hb₂ hb
  have h1 : 0 < 1 - τ₁ := by linarith
  have h2' : 0 < 1 - τ₂ := by linarith
  unfold Yform
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : (1 + b₂ * X) * (1 + (1 - τ₁) * b₁ + b₁ * X) - (1 + b₁ * X) * (1 + (1 - τ₂) * b₂ + b₂ * X)
      = (1 - τ₁) * (b₁ - b₂) + (τ₂ - τ₁) * (b₂ + b₁ * b₂ * X) := by ring
  have t1 : 0 ≤ (1 - τ₁) * (b₁ - b₂) := mul_nonneg h1.le (by linarith)
  have t2 : 0 < (τ₂ - τ₁) * (b₂ + b₁ * b₂ * X) := by
    apply mul_pos (by linarith); positivity
  linarith

/-! ### The equity term as a function of `X` -/

/-- The logarithm of `Gform`. -/
noncomputable def logG (b X : ℝ) : ℝ := -psi b X + log (1 + b + b * X) - log (1 + b * X)

/-- Its derivative. -/
noncomputable def dlogG (b X : ℝ) : ℝ := -dpsi b X + b / (1 + b + b * X) - b / (1 + b * X)

theorem logG_hasDerivAt (hb : 0 < b) (hX : 0 < X) : HasDerivAt (logG b) (dlogG b X) X := by
  have hψ := psi_hasDerivAt hb hX
  have h3 := hasDerivAt_log_affine (1 + b) hb (by positivity) hX
  have h4 := hasDerivAt_log_affine 1 hb one_pos hX
  exact (hψ.neg.add h3).sub h4

theorem dlogG_pos (hb : 1 ≤ b) (hX : 0 < X) : 0 < dlogG b X := by
  have hb0 : 0 < b := by linarith
  have hy : 0 < b * X := mul_pos hb0 hX
  have F1 := lt_log_one_add_of_pos hy
  have hN : b ^ 2 / ((2 + b * X) * (1 + b * X)) < -dpsi b X := by
    unfold dpsi
    rw [← neg_div, lt_div_iff₀ (by positivity)]
    have e : b ^ 2 / ((2 + b * X) * (1 + b * X)) * X ^ 2
        = 2 * (b * X) / (b * X + 2) - b / (1 + b * X) * X := by field_simp; ring
    rw [e]; linarith
  have hle : b ^ 2 / ((1 + b + b * X) * (1 + b * X)) ≤ b ^ 2 / ((2 + b * X) * (1 + b * X)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have e : b / (1 + b * X) - b / (1 + b + b * X) = b ^ 2 / ((1 + b + b * X) * (1 + b * X)) := by
    field_simp; ring
  unfold dlogG
  linarith

theorem logG_strictMonoOn (hb : 1 ≤ b) : StrictMonoOn (logG b) (Set.Ioi 0) := by
  have hb0 : 0 < b := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (logG_hasDerivAt hb0 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(logG_hasDerivAt hb0 hx).deriv]
    exact dlogG_pos hb hx

lemma Gform_eq_exp (hb : 0 < b) (hX : 0 < X) : Gform b X = exp (logG b X) := by
  have hy : 0 < b * X := mul_pos hb hX
  unfold Gform logG
  rw [phi_eq_exp hb hX, exp_sub, exp_add, exp_log (by positivity), exp_log (by positivity)]

/-- The equity term rises with `X`. -/
theorem Gform_strictMonoOn (hb : 1 ≤ b) : StrictMonoOn (Gform b) (Set.Ioi 0) := by
  have hb0 : 0 < b := by linarith
  intro x hx y hy hxy
  rw [Gform_eq_exp hb0 hx, Gform_eq_exp hb0 hy]
  exact exp_lt_exp.mpr (logG_strictMonoOn hb hx hy hxy)

end core

end Leland
