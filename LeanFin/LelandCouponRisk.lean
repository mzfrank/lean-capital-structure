import LeanFin.LelandTableII

/-!
# Leland (1994), Table II: the optimal coupon and asset risk

Leland's Table II marks the effect of asset risk on the optimal coupon as U shaped. This file
proves it. There is a level of asset variance below which the optimal coupon falls strictly as
risk rises, and above which it rises strictly.

With the riskless rate fixed, the coupon is a constant times `h(X) = φ(b, X)(1 + X)/X`, where
`X = 2r/σ²`. The derivative of `log h` is `m(X)/X²` with

  `m(X) = log (1 + bX) - bX/(1 + bX) - X/(1 + X)`.

The proof shows that `m` is negative up to one point and positive after it.

* `m(0) = 0`, and the derivative of `m` has the sign of the cubic
  `q(X) = b² X (1 + X)² - (1 + bX)²`.
* `q` is negative up to one point `X₀` and positive after it. So `m` falls from zero and then
  rises.
* `m` is eventually positive because the logarithm is unbounded. So `m` crosses zero exactly once.
-/

namespace Leland
open Real Set

section
variable {b X : ℝ}

/-- The numerator of the derivative of `log h`. -/
noncomputable def mfun (b X : ℝ) : ℝ := log (1 + b * X) - b * X / (1 + b * X) - X / (1 + X)

/-- The cubic that signs the derivative of `mfun`. -/
noncomputable def qpoly (b X : ℝ) : ℝ := b ^ 2 * X * (1 + X) ^ 2 - (1 + b * X) ^ 2

lemma mfun_zero : mfun b 0 = 0 := by simp [mfun]

theorem mfun_hasDerivAt (hb : 0 < b) (hX : 0 ≤ X) :
    HasDerivAt (mfun b) (qpoly b X / ((1 + b * X) ^ 2 * (1 + X) ^ 2)) X := by
  have h1 : 0 < 1 + b * X := by positivity
  have h2 : 0 < 1 + X := by positivity
  have hlin : HasDerivAt (fun x => 1 + b * x) b X := by
    simpa using ((hasDerivAt_id X).const_mul b).const_add 1
  have hbx : HasDerivAt (fun x => b * x) b X := by
    simpa using (hasDerivAt_id X).const_mul b
  have hx1 : HasDerivAt (fun x => 1 + x) 1 X := by
    simpa using (hasDerivAt_id X).const_add 1
  have hA := hlin.log h1.ne'
  have hB := hbx.div hlin h1.ne'
  have hC := (hasDerivAt_id' X).div hx1 h2.ne'
  have key := (hA.sub hB).sub hC
  show HasDerivAt (fun x => log (1 + b * x) - b * x / (1 + b * x) - x / (1 + x)) _ X
  convert key using 1
  unfold qpoly
  field_simp
  ring

lemma qpoly_eq (b X : ℝ) :
    qpoly b X = X * (b ^ 2 * X ^ 2 + b ^ 2 * X + b ^ 2 - 2 * b) - 1 := by
  unfold qpoly; ring

/-- The cubic is negative up to one point and positive after it. -/
theorem qpoly_root (hb : 1 ≤ b) :
    ∃ X0, 0 < X0 ∧ (∀ X, 0 < X → X < X0 → qpoly b X < 0) ∧ (∀ X, X0 < X → 0 < qpoly b X) := by
  have hb0 : 0 < b := by linarith
  have hcont : ContinuousOn (qpoly b) (Icc 0 2) := by unfold qpoly; fun_prop
  have h0 : qpoly b 0 = -1 := by simp [qpoly]
  have h2 : 0 < qpoly b 2 := by rw [qpoly_eq]; nlinarith
  obtain ⟨X0, hX0, hq⟩ := intermediate_value_Icc (by norm_num) hcont
    (show (0 : ℝ) ∈ Icc (qpoly b 0) (qpoly b 2) from ⟨by rw [h0]; norm_num, h2.le⟩)
  have hpos : 0 < X0 := by
    rcases hX0.1.eq_or_lt with h | h
    · rw [← h, h0] at hq; norm_num at hq
    · exact h
  have hw : X0 * (b ^ 2 * X0 ^ 2 + b ^ 2 * X0 + b ^ 2 - 2 * b) = 1 := by
    have := qpoly_eq b X0; linarith
  have hw0 : 0 < b ^ 2 * X0 ^ 2 + b ^ 2 * X0 + b ^ 2 - 2 * b := by
    by_contra h
    push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le h
    linarith
  refine ⟨X0, hpos, ?_, ?_⟩
  · intro X hX hlt
    rw [qpoly_eq]
    have hd : 0 < b ^ 2 * (X0 - X) * (X0 + X + 1) := by
      have : 0 < X0 - X := by linarith
      positivity
    have hwX : b ^ 2 * X ^ 2 + b ^ 2 * X + b ^ 2 - 2 * b
        < b ^ 2 * X0 ^ 2 + b ^ 2 * X0 + b ^ 2 - 2 * b := by nlinarith
    by_cases hc : b ^ 2 * X ^ 2 + b ^ 2 * X + b ^ 2 - 2 * b ≤ 0
    · have := mul_nonpos_of_nonneg_of_nonpos hX.le hc
      linarith
    · push Not at hc
      have s1 := mul_lt_mul_of_pos_right hlt hc
      have s2 := mul_lt_mul_of_pos_left hwX hpos
      linarith
  · intro X hlt
    rw [qpoly_eq]
    have hX : 0 < X := hpos.trans hlt
    have hd : 0 < b ^ 2 * (X - X0) * (X0 + X + 1) := by
      have : 0 < X - X0 := by linarith
      positivity
    have hwX : b ^ 2 * X0 ^ 2 + b ^ 2 * X0 + b ^ 2 - 2 * b
        < b ^ 2 * X ^ 2 + b ^ 2 * X + b ^ 2 - 2 * b := by nlinarith
    have s1 := mul_lt_mul_of_pos_right hlt (hw0.trans hwX)
    have s2 := mul_lt_mul_of_pos_left hwX hpos
    linarith

lemma two_lt_log_seventeen : (2 : ℝ) < log 17 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  -- `exp (1/2) ≤ 2` because `1/2 ≤ exp (-1/2)`
  have h1 : (1 : ℝ) / 2 ≤ exp (-(1 / 2)) := by
    have := add_one_le_exp (-(1 / 2 : ℝ)); linarith
  have hp := exp_pos ((1 : ℝ) / 2)
  have h2 : exp ((1 : ℝ) / 2) ≤ 2 := by
    have e : exp (-(1 / 2 : ℝ)) * exp (1 / 2) = 1 := by rw [← exp_add]; simp
    nlinarith
  have e : exp (2 : ℝ) = (exp (1 / 2) * exp (1 / 2)) * (exp (1 / 2) * exp (1 / 2)) := by
    rw [← exp_add, ← exp_add]; norm_num
  rw [e]
  have h3 : exp ((1 : ℝ) / 2) * exp (1 / 2) ≤ 4 := by nlinarith
  have h4 : 0 < exp ((1 : ℝ) / 2) * exp (1 / 2) := by positivity
  nlinarith

/-- `mfun` is negative up to one point and positive after it. -/
theorem mfun_sign (hb : 1 ≤ b) :
    ∃ Xs, 0 < Xs ∧ (∀ X, 0 < X → X < Xs → mfun b X < 0) ∧ (∀ X, Xs < X → 0 < mfun b X) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨X0, hX0, hneg, hposq⟩ := qpoly_root hb
  have hanti : StrictAntiOn (mfun b) (Icc 0 X0) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 X0)
    · intro x hx
      exact (mfun_hasDerivAt hb0 hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(mfun_hasDerivAt hb0 hx.1.le).deriv]
      have := hx.1
      exact div_neg_of_neg_of_pos (hneg x hx.1 hx.2) (by positivity)
  have hmono : StrictMonoOn (mfun b) (Ici X0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici X0)
    · intro x hx
      exact (mfun_hasDerivAt hb0 (hX0.le.trans hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hX0.trans hx
      rw [(mfun_hasDerivAt hb0 hx0.le).deriv]
      exact div_pos (hposq x hx) (by positivity)
  have hm0 : mfun b X0 < 0 := by
    have := hanti (left_mem_Icc.mpr hX0.le) (right_mem_Icc.mpr hX0.le) hX0
    rwa [mfun_zero] at this
  have hX1 : 0 < mfun b (X0 + 16) := by
    have hx : 0 < X0 + 16 := by linarith
    have hy : 16 ≤ b * (X0 + 16) := by nlinarith
    have hlog : log 17 ≤ log (1 + b * (X0 + 16)) := log_le_log (by norm_num) (by linarith)
    have f1 : b * (X0 + 16) / (1 + b * (X0 + 16)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have f2 : (X0 + 16) / (1 + (X0 + 16)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have := two_lt_log_seventeen
    unfold mfun
    linarith
  have hcont : ContinuousOn (mfun b) (Icc X0 (X0 + 16)) := fun x hx =>
    (mfun_hasDerivAt hb0 (hX0.le.trans hx.1)).continuousAt.continuousWithinAt
  obtain ⟨Xs, hXs, hms⟩ := intermediate_value_Icc (by linarith : X0 ≤ X0 + 16) hcont
    (show (0 : ℝ) ∈ Icc (mfun b X0) (mfun b (X0 + 16)) from ⟨hm0.le, hX1.le⟩)
  have hXs0 : X0 < Xs := by
    rcases hXs.1.eq_or_lt with h | h
    · rw [← h] at hms; linarith
    · exact h
  refine ⟨Xs, hX0.trans hXs0, ?_, ?_⟩
  · intro X hX hlt
    rcases le_or_gt X X0 with h | h
    · have := hanti (left_mem_Icc.mpr hX0.le) ⟨hX.le, h⟩ hX
      rwa [mfun_zero] at this
    · have := hmono (mem_Ici.mpr h.le) (mem_Ici.mpr hXs0.le) hlt
      linarith
  · intro X hlt
    have := hmono (mem_Ici.mpr hXs0.le) (mem_Ici.mpr (hXs0.le.trans hlt.le)) hlt
    linarith

/-- The coupon per unit of `V r/(1-τ)`, as a function of `X`. -/
noncomputable def hform (b X : ℝ) : ℝ := phi b X * (1 + X) / X

/-- Its logarithm. -/
noncomputable def logH (b X : ℝ) : ℝ := -psi b X + log (1 + X) - log X

theorem logH_hasDerivAt (hb : 0 < b) (hX : 0 < X) :
    HasDerivAt (logH b) (mfun b X / X ^ 2) X := by
  have hψ := psi_hasDerivAt hb hX
  have hx1 : HasDerivAt (fun x => 1 + x) 1 X := by
    simpa using (hasDerivAt_id X).const_add 1
  have h3 := hx1.log (by positivity : (1 + X) ≠ 0)
  have h4 := hasDerivAt_log hX.ne'
  have key := (hψ.neg.add h3).sub h4
  show HasDerivAt (fun x => -psi b x + log (1 + x) - log x) _ X
  convert key using 1
  unfold dpsi mfun
  have : 0 < 1 + b * X := by positivity
  field_simp
  ring

lemma hform_eq_exp (hb : 0 < b) (hX : 0 < X) : hform b X = exp (logH b X) := by
  unfold hform logH
  rw [phi_eq_exp hb hX, exp_sub, exp_add, exp_log (by positivity), exp_log hX]

/-- **The U shape in `X`.** -/
theorem hform_U (hb : 1 ≤ b) :
    ∃ Xs, 0 < Xs ∧ StrictAntiOn (hform b) (Ioc 0 Xs) ∧ StrictMonoOn (hform b) (Ici Xs) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨Xs, hXs, hneg, hpos⟩ := mfun_sign hb
  have hanti : StrictAntiOn (logH b) (Ioc 0 Xs) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 Xs)
    · intro x hx
      exact (logH_hasDerivAt hb0 hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(logH_hasDerivAt hb0 hx.1).deriv]
      have := hx.1
      exact div_neg_of_neg_of_pos (hneg x hx.1 hx.2) (by positivity)
  have hmono : StrictMonoOn (logH b) (Ici Xs) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici Xs)
    · intro x hx
      exact (logH_hasDerivAt hb0 (hXs.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := hXs.trans hx
      rw [(logH_hasDerivAt hb0 hx0).deriv]
      exact div_pos (hpos x hx) (by positivity)
  refine ⟨Xs, hXs, ?_, ?_⟩
  · intro x hx y hy hxy
    rw [hform_eq_exp hb0 hx.1, hform_eq_exp hb0 hy.1]
    exact exp_lt_exp.mpr (hanti hx hy hxy)
  · intro x hx y hy hxy
    rw [hform_eq_exp hb0 (hXs.trans_le hx), hform_eq_exp hb0 (hXs.trans_le hy)]
    exact exp_lt_exp.mpr (hmono hx hy hxy)

end

section
variable {r s2 α τ V : ℝ}

theorem Copt_eq_hform (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (V : ℝ) : Copt r s2 α τ V = V * r / (1 - τ) * hform (bb α τ) (expo r s2) := by
  have hX := expo_pos hr hs
  have h1t : 0 < 1 - τ := by linarith
  unfold Copt
  rw [cstar_formula hr hs hα hτ0 hτ1]
  unfold hform
  field_simp

/-- **Table II, coupon, asset risk column.** The optimal coupon is U shaped in asset variance.
There is a level `σ²*` such that the coupon falls strictly with asset variance up to `σ²*` and
rises strictly beyond it. -/
theorem Copt_U_shape (hr : 0 < r) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    ∃ sStar, 0 < sStar ∧
      StrictAntiOn (fun s2 => Copt r s2 α τ V) (Ioc 0 sStar) ∧
      StrictMonoOn (fun s2 => Copt r s2 α τ V) (Ici sStar) := by
  obtain ⟨Xs, hXs, hanti, hmono⟩ := hform_U (one_le_bb hα hτ0 hτ1)
  have h1t : 0 < 1 - τ := by linarith
  have hk : 0 < V * r / (1 - τ) := by positivity
  have hsS : 0 < 2 * r / Xs := by positivity
  refine ⟨2 * r / Xs, hsS, ?_, ?_⟩
  · intro s hs s' hs' hss
    have h1 : Xs ≤ expo r s := by
      unfold expo; rw [le_div_iff₀ hs.1]
      have := (le_div_iff₀ hXs).mp hs.2; linarith
    have h2 : Xs ≤ expo r s' := by
      unfold expo; rw [le_div_iff₀ hs'.1]
      have := (le_div_iff₀ hXs).mp hs'.2; linarith
    have := hmono (mem_Ici.mpr h2) (mem_Ici.mpr h1) (expo_strictAnti_s2 hr hs.1 hss)
    show Copt r s' α τ V < Copt r s α τ V
    rw [Copt_eq_hform hr hs.1 hα hτ0 hτ1, Copt_eq_hform hr hs'.1 hα hτ0 hτ1]
    exact mul_lt_mul_of_pos_left this hk
  · intro s hs s' hs' hss
    have hs0 : 0 < s := hsS.trans_le hs
    have hs0' : 0 < s' := hs0.trans hss
    have h1 : expo r s ≤ Xs := by
      unfold expo; rw [div_le_iff₀ hs0]
      have := (div_le_iff₀ hXs).mp (mem_Ici.mp hs); linarith
    have h2 : expo r s' ≤ Xs := by
      unfold expo; rw [div_le_iff₀ hs0']
      have := (div_le_iff₀ hXs).mp (mem_Ici.mp hs'); linarith
    have := hanti ⟨expo_pos hr hs0', h2⟩ ⟨expo_pos hr hs0, h1⟩ (expo_strictAnti_s2 hr hs0 hss)
    show Copt r s α τ V < Copt r s' α τ V
    rw [Copt_eq_hform hr hs0 hα hτ0 hτ1, Copt_eq_hform hr hs0' hα hτ0 hτ1]
    exact mul_lt_mul_of_pos_left this hk

end

end Leland
