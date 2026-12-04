import LeanFin.Leland
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Leland (1994): optimal leverage falls with asset risk

Leland writes that "the optimal leverage ratios of riskier firms will always be less" (p. 1229),
on the evidence of numerical examples. This file proves it.

By `depends_only_on_X`, optimal leverage depends on `r` and `σ²` only through `X = 2r/σ²`. With
`b = 1 + α (1 - τ) / τ` and `φ = (1 + b X) ^ (-1/X)`,

  L*(X) = φ (1 + (1 - τ) b + b X) / ((1 + b X) (1 - τ + τ φ)).

We show that `log L*` has a positive derivative in `X`. The first factor of `L*` rises with `X`
and the second falls. The proof bounds the gain from below using `log (1 + y) > 2y / (2 + y)` and
the loss from above using `φ < (1 + y) / (2 + y)`, where `y = b X`.
-/

namespace Leland
open Real

/-- `ψ(X) = log (1 + b X) / X`, so that `φ = exp (-ψ)`. -/
noncomputable def psi (b X : ℝ) : ℝ := log (1 + b * X) / X
/-- The derivative of `ψ`. -/
noncomputable def dpsi (b X : ℝ) : ℝ := (b / (1 + b * X) * X - log (1 + b * X)) / X ^ 2
/-- The logarithm of optimal leverage as a function of `X`. -/
noncomputable def logLev (b τ X : ℝ) : ℝ :=
  -psi b X - log (1 - τ + τ * exp (-psi b X)) + log (1 + (1 - τ) * b + b * X) - log (1 + b * X)
/-- Its derivative. -/
noncomputable def dlogLev (b τ X : ℝ) : ℝ :=
  -dpsi b X - τ * (exp (-psi b X) * -dpsi b X) / (1 - τ + τ * exp (-psi b X))
    + b / (1 + (1 - τ) * b + b * X) - b / (1 + b * X)
/-- Optimal leverage in closed form. -/
noncomputable def Lform (b τ X : ℝ) : ℝ :=
  phi b X * (1 + (1 - τ) * b + b * X) / ((1 + b * X) * (1 - τ + τ * phi b X))

section
variable {b τ X : ℝ}

lemma hasDerivAt_log_affine (a : ℝ) (hb : 0 < b) (ha : 0 < a) (hX : 0 < X) :
    HasDerivAt (fun x => log (a + b * x)) (b / (a + b * X)) X := by
  have h1 : HasDerivAt (fun x => a + b * x) b X := by
    simpa using ((hasDerivAt_id X).const_mul b).const_add a
  exact h1.log (by positivity)

theorem psi_hasDerivAt (hb : 0 < b) (hX : 0 < X) : HasDerivAt (psi b) (dpsi b X) X := by
  have hl := hasDerivAt_log_affine 1 hb one_pos hX
  have := hl.div (hasDerivAt_id' X) hX.ne'
  show HasDerivAt (fun x => log (1 + b * x) / x) ((b / (1 + b * X) * X - log (1 + b * X)) / X ^ 2) X
  convert this using 1
  ring

lemma w_pos (hτ0 : 0 < τ) (hτ1 : τ < 1) (t : ℝ) : 0 < 1 - τ + τ * exp t := by
  have := mul_pos hτ0 (exp_pos t); linarith

theorem logLev_hasDerivAt (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hX : 0 < X) :
    HasDerivAt (logLev b τ) (dlogLev b τ X) X := by
  have hψ := psi_hasDerivAt hb hX
  have he : HasDerivAt (fun x => exp (-psi b x)) (exp (-psi b X) * -dpsi b X) X := hψ.neg.exp
  have hin : HasDerivAt (fun x => 1 - τ + τ * exp (-psi b x)) (τ * (exp (-psi b X) * -dpsi b X)) X :=
    (he.const_mul τ).const_add (1 - τ)
  have h2 := hin.log (w_pos hτ0 hτ1 _).ne'
  have hc : 0 < 1 + (1 - τ) * b := by nlinarith
  have h3 := hasDerivAt_log_affine (1 + (1 - τ) * b) hb hc hX
  have h4 := hasDerivAt_log_affine 1 hb one_pos hX
  exact ((hψ.neg.sub h2).add h3).sub h4

/-- The upper bound on `φ` used for the loss in the second factor. -/
lemma exp_neg_psi_lt (hb : 1 ≤ b) (hX : 0 < X) :
    exp (-psi b X) < (1 + b * X) / (2 + b * X) := by
  have hb0 : 0 < b := by linarith
  have hy : 0 < b * X := mul_pos hb0 hX
  have F1 := lt_log_one_add_of_pos hy
  have hℓ : b * X / (1 + b * X) < log (1 + b * X) := by
    refine lt_of_le_of_lt ?_ F1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hℓ0 : 0 < log (1 + b * X) := lt_trans (by positivity) hℓ
  have hXy : X ≤ b * X := by nlinarith
  have h1 : 1 / (1 + b * X) < log (1 + b * X) / (b * X) := by
    rw [div_lt_div_iff₀ (by positivity) hy]
    have := (div_lt_iff₀ (by positivity : 0 < 1 + b * X)).mp hℓ
    linarith
  have h2 : log (1 + b * X) / (b * X) ≤ log (1 + b * X) / X :=
    div_le_div_of_nonneg_left hℓ0.le hX hXy
  have hq : 0 < (2 + b * X) / (1 + b * X) := by positivity
  have hq1 : (2 + b * X) / (1 + b * X) ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq (by positivity)] at h; linarith
  have h3 : log ((2 + b * X) / (1 + b * X)) < 1 / (1 + b * X) := by
    have := log_lt_sub_one_of_pos hq hq1
    have e : (2 + b * X) / (1 + b * X) - 1 = 1 / (1 + b * X) := by field_simp; ring
    rwa [e] at this
  have h4 : log ((2 + b * X) / (1 + b * X)) < psi b X := by unfold psi; linarith
  have := exp_lt_exp.mpr (neg_lt_neg h4)
  rw [exp_neg (log _), exp_log hq, inv_div] at this
  exact this

/-- The derivative of the logarithm of optimal leverage is positive. -/
theorem dlogLev_pos (hb : 1 ≤ b) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hX : 0 < X) : 0 < dlogLev b τ X := by
  have hb0 : 0 < b := by linarith
  have hy : 0 < b * X := mul_pos hb0 hX
  have F1 := lt_log_one_add_of_pos hy
  have F2 := exp_neg_psi_lt hb hX
  have hφ0 := exp_pos (-psi b X)
  have hw := w_pos hτ0 hτ1 (-psi b X)
  have h1t : 0 < 1 - τ := by linarith
  have hc : 0 < 1 + (1 - τ) * b + b * X := by nlinarith
  -- (2 + y) w < c₀ + y
  have hw2 : (2 + b * X) * (1 - τ + τ * exp (-psi b X)) < 1 + (1 - τ) * b + b * X := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2 + b * X)).mp F2
    nlinarith [mul_lt_mul_of_pos_left h hτ0]
  -- -ψ' > b² / ((2 + y)(1 + y))
  have hN : b ^ 2 / ((2 + b * X) * (1 + b * X)) < -dpsi b X := by
    unfold dpsi
    rw [← neg_div, lt_div_iff₀ (by positivity)]
    have e : b ^ 2 / ((2 + b * X) * (1 + b * X)) * X ^ 2
        = 2 * (b * X) / (b * X + 2) - b / (1 + b * X) * X := by field_simp; ring
    rw [e]; linarith
  unfold dlogLev
  generalize exp (-psi b X) = φ at *
  generalize dpsi b X = d at *
  have e : -d - τ * (φ * -d) / (1 - τ + τ * φ) + b / (1 + (1 - τ) * b + b * X) - b / (1 + b * X)
      = (1 - τ) * (-d / (1 - τ + τ * φ) - b ^ 2 / ((1 + (1 - τ) * b + b * X) * (1 + b * X))) := by
    field_simp
    ring
  rw [e]
  apply mul_pos h1t
  rw [sub_pos]
  have s1 : b ^ 2 / ((1 + (1 - τ) * b + b * X) * (1 + b * X))
      < b ^ 2 / ((2 + b * X) * (1 + b * X) * (1 - τ + τ * φ)) := by
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    nlinarith [mul_pos hb0 hX]
  have s2 : b ^ 2 / ((2 + b * X) * (1 + b * X) * (1 - τ + τ * φ)) < -d / (1 - τ + τ * φ) := by
    rw [← div_div]
    exact div_lt_div_of_pos_right hN hw
  exact s1.trans s2

/-- The logarithm of optimal leverage is strictly increasing in `X` on `X > 0`. -/
theorem logLev_strictMonoOn (hb : 1 ≤ b) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    StrictMonoOn (logLev b τ) (Set.Ioi 0) := by
  have hb0 : 0 < b := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (logLev_hasDerivAt hb0 hτ0 hτ1 hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(logLev_hasDerivAt hb0 hτ0 hτ1 hx).deriv]
    exact dlogLev_pos hb hτ0 hτ1 hx

lemma phi_eq_exp (hb : 0 < b) (hX : 0 < X) : phi b X = exp (-psi b X) := by
  unfold phi psi
  rw [rpow_def_of_pos (by positivity)]
  congr 1
  field_simp

lemma Lform_eq_exp (hb : 0 < b) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hX : 0 < X) :
    Lform b τ X = exp (logLev b τ X) := by
  have hy : 0 < b * X := mul_pos hb hX
  have hw := w_pos hτ0 hτ1 (-psi b X)
  have hc : 0 < 1 + (1 - τ) * b + b * X := by nlinarith
  unfold Lform logLev
  rw [phi_eq_exp hb hX, exp_sub, exp_add, exp_sub, exp_log hw, exp_log hc, exp_log (by positivity)]
  field_simp

/-- Optimal leverage in closed form is strictly increasing in `X`. -/
theorem Lform_strictMonoOn (hb : 1 ≤ b) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    StrictMonoOn (Lform b τ) (Set.Ioi 0) := by
  have hb0 : 0 < b := by linarith
  intro x hx y hy hxy
  rw [Lform_eq_exp hb0 hτ0 hτ1 hx, Lform_eq_exp hb0 hτ0 hτ1 hy]
  exact exp_lt_exp.mpr (logLev_strictMonoOn hb hτ0 hτ1 hx hy hxy)

end

section
variable {r s2 α τ V : ℝ}

lemma one_le_bb (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) : 1 ≤ bb α τ := by
  unfold bb
  have : 0 ≤ α * (1 - τ) / τ := div_nonneg (mul_nonneg hα (by linarith)) hτ0.le
  linarith

/-- Leland's optimal leverage ratio equals the closed form evaluated at `X = 2r/σ²`. -/
theorem Lopt_eq (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Lopt r s2 α τ V = Lform (bb α τ) τ (expo r s2) := by
  have hX := expo_pos hr hs
  have hb := bb_pos hα hτ0 hτ1
  have hφ := phi_pos hb hX
  have h1t : 0 < 1 - τ := by linarith
  have hy : 0 < bb α τ * expo r s2 := mul_pos hb hX
  have hbτ : α * (1 - τ) = (bb α τ - 1) * τ := by unfold bb; field_simp; ring
  have hnum : bb α τ * (1 + expo r s2) + (1 - α) * (1 - τ)
      = 1 + (1 - τ) * bb α τ + bb α τ * expo r s2 := by linear_combination -hbτ
  unfold Lopt Lform
  rw [Dopt_eq hr hs hα hτ0 hτ1 hV, vopt_eq hr hs hα hτ0 hτ1 hV, hnum]
  have hw : 0 < 1 - τ + τ * phi (bb α τ) (expo r s2) := by nlinarith [mul_pos hτ0 hφ]
  field_simp

/-- Table II: optimal leverage falls when asset risk rises. -/
theorem Lopt_decreasing_in_risk {s2' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hss : s2 < s2')
    (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Lopt r s2' α τ V < Lopt r s2 α τ V := by
  have hs' : 0 < s2' := hs.trans hss
  rw [Lopt_eq hr hs hα hτ0 hτ1 hV, Lopt_eq hr hs' hα hτ0 hτ1 hV]
  have hX : expo r s2' < expo r s2 := by
    unfold expo
    exact div_lt_div_of_pos_left (by positivity) hs hss
  exact Lform_strictMonoOn (one_le_bb hα hτ0 hτ1) hτ0 hτ1 (expo_pos hr hs') (expo_pos hr hs) hX

/-- Table II: optimal leverage rises with the riskfree rate. -/
theorem Lopt_increasing_in_rate {r' : ℝ} (hr : 0 < r) (hrr : r < r') (hs : 0 < s2)
    (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Lopt r s2 α τ V < Lopt r' s2 α τ V := by
  have hr' : 0 < r' := hr.trans hrr
  rw [Lopt_eq hr hs hα hτ0 hτ1 hV, Lopt_eq hr' hs hα hτ0 hτ1 hV]
  have hX : expo r s2 < expo r' s2 := by
    unfold expo
    exact div_lt_div_of_pos_right (by linarith) hs
  exact Lform_strictMonoOn (one_le_bb hα hτ0 hτ1) hτ0 hτ1 (expo_pos hr hs) (expo_pos hr' hs) hX

end
end Leland

#print axioms Leland.Lopt_decreasing_in_risk
#print axioms Leland.Lopt_increasing_in_rate
