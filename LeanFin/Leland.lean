import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Leland (1994), unprotected debt

Equation numbers refer to H. E. Leland, "Corporate Debt Value, Bond Covenants, and Optimal
Capital Structure", Journal of Finance 49 (1994), 1213 to 1252.

Notation. `r` is the riskless rate, `s2` the variance of asset returns (σ² in the paper),
`α` the fraction of value lost in bankruptcy, `τ` the corporate tax rate, `C` the coupon,
`V` asset value, and `VB` the asset value at which the firm defaults. The paper's exponent
X = 2r/σ² is `expo r s2`.

What this file takes as given. The paper derives the value functions (7), (12), (13) from a
stochastic differential equation, via the ordinary differential equation (3) and its boundary
conditions. `LelandODE.lean` checks that the formulas satisfy equation (3) and its boundary
conditions. The step from the stochastic differential equation to equation (3) is not checked.
Everything that follows from the formulas is.

All optimality results rest on one elementary inequality, `exp y ≥ 1 + y`.
-/

namespace Leland
open Real

/-! ## Definitions -/

/-- Equation (5): X = 2r/σ². -/
noncomputable def expo (r s2 : ℝ) : ℝ := 2 * r / s2

/-- Equation (7): value of debt when the firm defaults at `VB`. -/
noncomputable def debt (r s2 α C VB V : ℝ) : ℝ :=
  C / r + ((1 - α) * VB - C / r) * (V / VB) ^ (-expo r s2)

/-- Equation (13): value of equity when the firm defaults at `VB`. -/
noncomputable def equity (r s2 τ C VB V : ℝ) : ℝ :=
  V - (1 - τ) * C / r + ((1 - τ) * C / r - VB) * (V / VB) ^ (-expo r s2)

/-- Equation (12): total firm value, asset value plus tax benefits minus bankruptcy costs. -/
noncomputable def firmValue (r s2 α τ C VB V : ℝ) : ℝ :=
  V + τ * C / r * (1 - (V / VB) ^ (-expo r s2)) - α * VB * (V / VB) ^ (-expo r s2)

/-- Equation (14): the default boundary chosen by equity. -/
noncomputable def VBstar (r s2 τ C : ℝ) : ℝ := (1 - τ) * C / r * (expo r s2 / (1 + expo r s2))

/-! ## The accounting identity and the boundary conditions -/

/-- Equation (12) equals equation (7) plus equation (13), for any default boundary. -/
theorem firm_eq_debt_add_equity (r s2 α τ C VB V : ℝ) :
    firmValue r s2 α τ C VB V = debt r s2 α C VB V + equity r s2 τ C VB V := by
  unfold firmValue debt equity; ring

/-- At default, debt holders receive the assets net of bankruptcy costs. -/
theorem debt_at_default (r s2 α C VB : ℝ) (hVB : 0 < VB) :
    debt r s2 α C VB VB = (1 - α) * VB := by
  unfold debt; rw [div_self hVB.ne', one_rpow]; ring

/-- At default, equity is worth nothing. -/
theorem equity_at_default (r s2 τ C VB : ℝ) (hVB : 0 < VB) :
    equity r s2 τ C VB VB = 0 := by
  unfold equity; rw [div_self hVB.ne', one_rpow]; ring

/-- The second form of equation (14). -/
theorem VBstar_eq (r s2 τ C : ℝ) (hr : 0 < r) (hs : 0 < s2) :
    VBstar r s2 τ C = (1 - τ) * C / (r + s2 / 2) := by
  unfold VBstar expo
  field_simp
  ring

/-! ## Three inequalities from `exp y ≥ 1 + y`

Each is a statement about a positive number `u` or `t` and an exponent `X > 0`. The proof
writes the number as `exp (log u)` and applies `exp y ≥ 1 + y` once or twice. -/

/-- Used for limited liability. -/
lemma key_one {X u : ℝ} (hX : 0 < X) (hu : 0 < u) : 1 + X ≤ X * u + u ^ (-X) := by
  have h1 : log u + 1 ≤ u := by simpa [exp_log hu] using add_one_le_exp (log u)
  have h2 : log u * (-X) + 1 ≤ u ^ (-X) := by rw [rpow_def_of_pos hu]; exact add_one_le_exp _
  nlinarith [mul_le_mul_of_nonneg_left h1 hX.le]

/-- Used for the choice of default boundary. -/
lemma key_two {X t : ℝ} (hX : 0 < X) (ht : 0 < t) : (1 + X - X * t) * t ^ X ≤ 1 := by
  have h1 : log t + 1 ≤ t := by simpa [exp_log ht] using add_one_le_exp (log t)
  have h2 : log t * (-X) + 1 ≤ t ^ (-X) := by rw [rpow_def_of_pos ht]; exact add_one_le_exp _
  have hp : 0 < t ^ X := rpow_pos_of_pos ht X
  have hinv : t ^ (-X) * t ^ X = 1 := by rw [← rpow_add ht, neg_add_cancel, rpow_zero]
  have h3 : 1 + X - X * t ≤ t ^ (-X) := by nlinarith [mul_le_mul_of_nonneg_left h1 hX.le]
  calc (1 + X - X * t) * t ^ X ≤ t ^ (-X) * t ^ X := mul_le_mul_of_nonneg_right h3 hp.le
    _ = 1 := hinv

/-- Used for the choice of coupon. -/
lemma key_three {X t : ℝ} (hX : 0 < X) (ht : 0 < t) : (1 + X) * t - X ≤ t ^ (1 + X) := by
  have h1 : log t * X + 1 ≤ t ^ X := by rw [rpow_def_of_pos ht]; exact add_one_le_exp _
  have h2 : -log t + 1 ≤ t⁻¹ := by
    have := add_one_le_exp (-log t); rwa [exp_neg, exp_log ht] at this
  have h3 : -(t * log t) + t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 ht.le
    rw [mul_inv_cancel₀ ht.ne'] at this; linarith
  rw [rpow_add ht, rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]

/-! ## The default boundary

The paper chooses `VB` by smooth pasting and states (p. 1222 and footnote 20) that this
boundary (i) keeps equity nonnegative and (ii) maximizes equity value at every asset value.
Both are proved below without derivatives. -/

section Boundary
variable {r s2 τ C : ℝ}

lemma expo_pos (hr : 0 < r) (hs : 0 < s2) : 0 < expo r s2 := by unfold expo; positivity

lemma VBstar_pos (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) : 0 < VBstar r s2 τ C := by
  have := expo_pos hr hs
  unfold VBstar
  have : 0 < 1 - τ := by linarith
  positivity

/-- Limited liability: with the default boundary (14), equity is never negative. -/
theorem equity_nonneg (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) {V : ℝ} (hV : 0 < V) :
    0 ≤ equity r s2 τ C (VBstar r s2 τ C) V := by
  have hX := expo_pos hr hs
  set X := expo r s2
  set A := (1 - τ) * C / r with hA
  have hA0 : 0 < A := by rw [hA]; exact div_pos (mul_pos (by linarith) hC) hr
  have hB : VBstar r s2 τ C = A * (X / (1 + X)) := rfl
  have hB0 : 0 < A * (X / (1 + X)) := by positivity
  set u := V / (A * (X / (1 + X))) with hu
  have hu0 : 0 < u := div_pos hV hB0
  have hV' : V = A * (X / (1 + X)) * u := by rw [hu]; field_simp
  have hk := key_one hX hu0
  unfold equity
  rw [hB, ← hu]
  have : V - A + (A - A * (X / (1 + X))) * u ^ (-X) =
      A / (1 + X) * (X * u + u ^ (-X) - (1 + X)) := by
    rw [hV']; field_simp; ring
  rw [show V - (1 - τ) * C / r = V - A by rw [hA], this]
  exact mul_nonneg (by positivity) (by linarith)

/-- Footnote 20: the boundary (14) maximizes equity value at every asset value, among all
positive default boundaries. -/
theorem equity_le_at_VBstar (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C)
    {V B : ℝ} (hV : 0 < V) (hB : 0 < B) :
    equity r s2 τ C B V ≤ equity r s2 τ C (VBstar r s2 τ C) V := by
  have hX := expo_pos hr hs
  set X := expo r s2
  set A := (1 - τ) * C / r with hA
  have hA0 : 0 < A := by rw [hA]; exact div_pos (mul_pos (by linarith) hC) hr
  set Bs := VBstar r s2 τ C with hBs
  have hBsA : Bs = A * (X / (1 + X)) := rfl
  have hBs0 : 0 < Bs := by rw [hBsA]; positivity
  -- (V / B) ^ (-X) = B ^ X * V ^ (-X)
  have hsplit : ∀ b : ℝ, 0 < b → (V / b) ^ (-X) = b ^ X * V ^ (-X) := by
    intro b hb
    rw [div_rpow hV.le hb.le, rpow_neg hb.le]; field_simp
  set t := B / Bs with ht
  have ht0 : 0 < t := div_pos hB hBs0
  have hBt : B = Bs * t := by rw [ht]; field_simp
  have hk := key_two hX ht0
  have hVp : 0 < V ^ (-X) := rpow_pos_of_pos hV _
  have hBsp : 0 < Bs ^ X := rpow_pos_of_pos hBs0 _
  -- the inequality reduces to key_two
  have core : (A - B) * B ^ X ≤ (A - Bs) * Bs ^ X := by
    rw [hBt, mul_rpow hBs0.le ht0.le]
    have e1 : (A - Bs * t) * (Bs ^ X * t ^ X) = A / (1 + X) * Bs ^ X * ((1 + X - X * t) * t ^ X) := by
      rw [hBsA]; field_simp
    have e2 : (A - Bs) * Bs ^ X = A / (1 + X) * Bs ^ X * 1 := by rw [hBsA]; field_simp; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left hk (by positivity)
  unfold equity
  rw [hsplit B hB, hsplit Bs hBs0]
  have := mul_le_mul_of_nonneg_right core hVp.le
  nlinarith [this]

end Boundary

/-! ## The optimal coupon

With the boundary (14), firm value and debt value both have the form
`V * (1 + a * (c - h * c ^ (1 + X)))` in the coupon ratio `c = C / V`, equations (15) and (16).
One lemma covers both: the maximizer is `c = ((1 + X) * h) ^ (-1 / X)`, equations (19) and (21). -/

/-- The maximizer of `c - h * c ^ (1 + X)` over `c ≥ 0`. -/
noncomputable def cstar (X h : ℝ) : ℝ := ((1 + X) * h) ^ (-1 / X)

lemma cstar_pos {X h : ℝ} (hX : 0 < X) (hh : 0 < h) : 0 < cstar X h := by
  unfold cstar; exact rpow_pos_of_pos (by positivity) _

/-- At the maximizer, `(1 + X) * h * c ^ X = 1`: the first order condition. -/
lemma cstar_foc {X h : ℝ} (hX : 0 < X) (hh : 0 < h) : (1 + X) * h * cstar X h ^ X = 1 := by
  unfold cstar
  have hp : 0 < (1 + X) * h := by positivity
  rw [← rpow_mul hp.le, show -1 / X * X = -1 by field_simp, rpow_neg_one, mul_inv_cancel₀ hp.ne']

/-- The maximum value is `c* X / (1 + X)`. -/
lemma cstar_value {X h : ℝ} (hX : 0 < X) (hh : 0 < h) :
    cstar X h - h * cstar X h ^ (1 + X) = cstar X h * (X / (1 + X)) := by
  have hc := cstar_pos hX hh
  have hf := cstar_foc hX hh
  rw [rpow_add hc, rpow_one]
  have : h * cstar X h ^ X = 1 / (1 + X) := by field_simp; linarith
  calc cstar X h - h * (cstar X h * cstar X h ^ X)
      = cstar X h * (1 - h * cstar X h ^ X) := by ring
    _ = cstar X h * (X / (1 + X)) := by rw [this]; field_simp; ring

/-- `cstar` maximizes `c - h * c ^ (1 + X)` over all `c ≥ 0`. -/
theorem cstar_max {X h c : ℝ} (hX : 0 < X) (hh : 0 < h) (hc : 0 ≤ c) :
    c - h * c ^ (1 + X) ≤ cstar X h - h * cstar X h ^ (1 + X) := by
  have hs := cstar_pos hX hh
  rw [cstar_value hX hh]
  rcases hc.eq_or_lt with h0 | hpos
  · rw [← h0, zero_rpow (by linarith)]; simp; positivity
  · set t := c / cstar X h with ht
    have ht0 : 0 < t := div_pos hpos hs
    have hct : c = cstar X h * t := by rw [ht]; field_simp
    have hk := key_three hX ht0
    have hf := cstar_foc hX hh
    have hx : h * cstar X h ^ X = 1 / (1 + X) := by field_simp; linarith
    rw [hct, mul_rpow hs.le ht0.le, rpow_add hs, rpow_one]
    have e : cstar X h * t - h * (cstar X h * cstar X h ^ X * t ^ (1 + X)) =
        cstar X h * (t - (h * cstar X h ^ X) * t ^ (1 + X)) := by ring
    rw [e, hx]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have h1X : 0 < 1 + X := by linarith
    have e2 : t - 1 / (1 + X) * t ^ (1 + X) = ((1 + X) * t - t ^ (1 + X)) / (1 + X) := by
      field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right (by linarith) h1X.le

/-- A larger `h` gives a smaller maximizer. -/
theorem cstar_strictAnti {X h₁ h₂ : ℝ} (hX : 0 < X) (h1 : 0 < h₁) (h12 : h₁ < h₂) :
    cstar X h₂ < cstar X h₁ := by
  unfold cstar
  have p1 : 0 < (1 + X) * h₁ := by positivity
  have p2 : 0 < (1 + X) * h₂ := by nlinarith
  rw [rpow_def_of_pos p1, rpow_def_of_pos p2, exp_lt_exp]
  have hl : log ((1 + X) * h₁) < log ((1 + X) * h₂) := log_lt_log p1 (by nlinarith)
  have hneg : -1 / X < 0 := by apply div_neg_of_neg_of_pos <;> linarith
  nlinarith

/-! ## The paper's constants m, h, k and equations (15), (16), (19), (21) -/

section Optimum
variable (r s2 α τ : ℝ)

/-- The constant `m`, p. 1223. -/
noncomputable def mm : ℝ :=
  ((1 - τ) * expo r s2 / (r * (1 + expo r s2))) ^ expo r s2 / (1 + expo r s2)
/-- The constant `h`, p. 1223. -/
noncomputable def hh : ℝ := (1 + expo r s2 + α * (1 - τ) * expo r s2 / τ) * mm r s2 τ
/-- The constant `k`, p. 1223. -/
noncomputable def kk : ℝ := (1 + expo r s2 - (1 - α) * (1 - τ) * expo r s2) * mm r s2 τ

variable {r s2 α τ}

lemma mm_pos (hr : 0 < r) (hs : 0 < s2) (hτ1 : τ < 1) : 0 < mm r s2 τ := by
  have hX := expo_pos hr hs
  have : 0 < 1 - τ := by linarith
  unfold mm; exact div_pos (rpow_pos_of_pos (by positivity) _) (by linarith)

lemma hh_pos (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    0 < hh r s2 α τ := by
  have hX := expo_pos hr hs
  have : 0 < 1 - τ := by linarith
  unfold hh; exact mul_pos (by positivity) (mm_pos hr hs hτ1)

lemma kk_pos (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    0 < kk r s2 α τ := by
  have hX := expo_pos hr hs
  have h1 : (1 - α) * (1 - τ) ≤ 1 := by nlinarith
  unfold kk
  refine mul_pos ?_ (mm_pos hr hs hτ1)
  nlinarith [mul_le_mul_of_nonneg_right h1 hX.le]

/-- `h > k`, so the value maximizing coupon is below the debt capacity coupon (p. 1229). -/
theorem kk_lt_hh (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    kk r s2 α τ < hh r s2 α τ := by
  have hX := expo_pos hr hs
  have hm := mm_pos hr hs hτ1
  have : 0 < 1 - τ := by linarith
  have hpos : 0 < α * (1 - τ) * expo r s2 / τ + (1 - α) * (1 - τ) * expo r s2 := by
    rcases hα0.eq_or_lt with h | h
    · rw [← h]; simp; positivity
    · have : 0 < α * (1 - τ) * expo r s2 / τ := by positivity
      have : 0 ≤ (1 - α) * (1 - τ) * expo r s2 := by
        apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) hX.le
      linarith
  unfold kk hh
  nlinarith [mul_pos hpos hm]

/-- Equation (16): with the boundary (14), firm value equals
`V + (τ C / r) (1 - h (C / V) ^ X)`. -/
theorem firmValue_at_VBstar (hr : 0 < r) (hs : 0 < s2) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {C V : ℝ} (hC : 0 < C) (hV : 0 < V) :
    firmValue r s2 α τ C (VBstar r s2 τ C) V =
      V + τ * C / r * (1 - hh r s2 α τ * (C / V) ^ expo r s2) := by
  obtain ⟨X, hXe⟩ : ∃ X, X = expo r s2 := ⟨_, rfl⟩
  have hX : 0 < X := hXe ▸ expo_pos hr hs
  have h1t : 0 < 1 - τ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - τ) * X / (r * (1 + X)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (mul_pos h1t hX) (by positivity)
  have hκr : κ * (r * (1 + X)) = (1 - τ) * X := by rw [hκ]; field_simp
  have hB : VBstar r s2 τ C = κ * C := by
    unfold VBstar; rw [← hXe, hκ]; field_simp
  have hp : (V / (κ * C)) ^ (-X) = κ ^ X * (C / V) ^ X := by
    rw [div_rpow hV.le (by positivity), rpow_neg hV.le, rpow_neg (by positivity),
      mul_rpow hκ0.le hC.le, div_rpow hC.le hV.le]
    field_simp
  have hm : mm r s2 τ = κ ^ X / (1 + X) := by
    unfold mm; rw [← hXe, ← hκ]
  have hfac : (1 + X + α * (1 - τ) * X / τ) * (κ ^ X / (1 + X)) = κ ^ X * (1 + α * r * κ / τ) := by
    rw [show α * (1 - τ) * X = α * (κ * (r * (1 + X))) by rw [hκr]; ring]
    field_simp
  unfold firmValue hh
  rw [← hXe, hB, hp, hm, hfac]
  field_simp
  ring

/-- Equation (21) and the maximum value (23): the coupon `C* = V ((1 + X) h) ^ (-1/X)`
maximizes firm value over all positive coupons. -/
theorem optimal_coupon (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {C V : ℝ} (hC : 0 < C) (hV : 0 < V) :
    firmValue r s2 α τ C (VBstar r s2 τ C) V ≤
      V * (1 + τ / r * (cstar (expo r s2) (hh r s2 α τ) * (expo r s2 / (1 + expo r s2)))) := by
  have hX := expo_pos hr hs
  have hh0 := hh_pos hr hs hα hτ0 hτ1
  rw [firmValue_at_VBstar hr hs hτ0 hτ1 hC hV]
  have hc : 0 ≤ C / V := (div_pos hC hV).le
  have hmax := cstar_max hX hh0 hc
  rw [cstar_value hX hh0] at hmax
  have e : V + τ * C / r * (1 - hh r s2 α τ * (C / V) ^ expo r s2) =
      V * (1 + τ / r * (C / V - hh r s2 α τ * (C / V) ^ (1 + expo r s2))) := by
    rw [rpow_add (div_pos hC hV), rpow_one]; field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ hV.le
  have : 0 ≤ τ / r := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmax this]

/-- The bound in `optimal_coupon` is attained at `C = V * cstar`. -/
theorem optimal_coupon_attained (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {V : ℝ} (hV : 0 < V) :
    firmValue r s2 α τ (V * cstar (expo r s2) (hh r s2 α τ)) (VBstar r s2 τ (V * cstar (expo r s2) (hh r s2 α τ))) V =
      V * (1 + τ / r * (cstar (expo r s2) (hh r s2 α τ) * (expo r s2 / (1 + expo r s2)))) := by
  have hX := expo_pos hr hs
  have hh0 := hh_pos hr hs hα hτ0 hτ1
  have hc := cstar_pos hX hh0
  rw [firmValue_at_VBstar hr hs hτ0 hτ1 (mul_pos hV hc) hV, ← cstar_value hX hh0,
    mul_div_cancel_left₀ _ hV.ne', rpow_add hc, rpow_one]
  field_simp

/-- Equation (15): with the boundary (14), debt value equals `(C / r) (1 - k (C / V) ^ X)`. -/
theorem debt_at_VBstar (hr : 0 < r) (hs : 0 < s2) (hτ1 : τ < 1)
    {C V : ℝ} (hC : 0 < C) (hV : 0 < V) :
    debt r s2 α C (VBstar r s2 τ C) V = C / r * (1 - kk r s2 α τ * (C / V) ^ expo r s2) := by
  obtain ⟨X, hXe⟩ : ∃ X, X = expo r s2 := ⟨_, rfl⟩
  have hX : 0 < X := hXe ▸ expo_pos hr hs
  have h1t : 0 < 1 - τ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - τ) * X / (r * (1 + X)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (mul_pos h1t hX) (by positivity)
  have hκr : κ * (r * (1 + X)) = (1 - τ) * X := by rw [hκ]; field_simp
  have hB : VBstar r s2 τ C = κ * C := by
    unfold VBstar; rw [← hXe, hκ]; field_simp
  have hp : (V / (κ * C)) ^ (-X) = κ ^ X * (C / V) ^ X := by
    rw [div_rpow hV.le (by positivity), rpow_neg hV.le, rpow_neg (by positivity),
      mul_rpow hκ0.le hC.le, div_rpow hC.le hV.le]
    field_simp
  have hm : mm r s2 τ = κ ^ X / (1 + X) := by
    unfold mm; rw [← hXe, ← hκ]
  have hfac : (1 + X - (1 - α) * (1 - τ) * X) * (κ ^ X / (1 + X)) = κ ^ X * (1 - (1 - α) * r * κ) := by
    rw [show (1 - α) * (1 - τ) * X = (1 - α) * (κ * (r * (1 + X))) by rw [hκr]; ring]
    field_simp
  unfold debt kk
  rw [← hXe, hB, hp, hm, hfac]
  field_simp
  ring

/-- Equations (19) and (20): debt value is maximized over positive coupons at
`Cmax = V ((1 + X) k) ^ (-1/X)`, so debt capacity is finite. -/
theorem debt_capacity (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {C V : ℝ} (hC : 0 < C) (hV : 0 < V) :
    debt r s2 α C (VBstar r s2 τ C) V ≤
      V / r * (cstar (expo r s2) (kk r s2 α τ) * (expo r s2 / (1 + expo r s2))) := by
  have hX := expo_pos hr hs
  have hk0 := kk_pos hr hs hα0 hτ0 hτ1
  rw [debt_at_VBstar hr hs hτ1 hC hV]
  have hc : 0 ≤ C / V := (div_pos hC hV).le
  have hmax := cstar_max hX hk0 hc
  rw [cstar_value hX hk0] at hmax
  have e : C / r * (1 - kk r s2 α τ * (C / V) ^ expo r s2) =
      V / r * (C / V - kk r s2 α τ * (C / V) ^ (1 + expo r s2)) := by
    rw [rpow_add (div_pos hC hV), rpow_one]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hmax (by positivity)

/-- The bound in `debt_capacity` is attained at `C = V * cstar X k`, equation (19). -/
theorem debt_capacity_attained (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {V : ℝ} (hV : 0 < V) :
    debt r s2 α (V * cstar (expo r s2) (kk r s2 α τ)) (VBstar r s2 τ (V * cstar (expo r s2) (kk r s2 α τ))) V =
      V / r * (cstar (expo r s2) (kk r s2 α τ) * (expo r s2 / (1 + expo r s2))) := by
  have hX := expo_pos hr hs
  have hk0 := kk_pos hr hs hα0 hτ0 hτ1
  have hc := cstar_pos hX hk0
  rw [debt_at_VBstar hr hs hτ1 (mul_pos hV hc) hV, ← cstar_value hX hk0,
    mul_div_cancel_left₀ _ hV.ne', rpow_add hc, rpow_one]
  field_simp

/-- The value maximizing coupon is below the debt capacity coupon, p. 1229. -/
theorem optimal_coupon_below_capacity (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    cstar (expo r s2) (hh r s2 α τ) < cstar (expo r s2) (kk r s2 α τ) :=
  cstar_strictAnti (expo_pos hr hs) (kk_pos hr hs hα0 hτ0 hτ1) (kk_lt_hh hr hs hα0 hα1 hτ0 hτ1)

/-! ## Comparative statics in α and τ (Table II, columns α and τ, row C*) -/

/-- Table II: the optimal coupon falls as bankruptcy costs rise. -/
theorem optimal_coupon_decreasing_in_alpha (hr : 0 < r) (hs : 0 < s2) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {α₁ α₂ : ℝ} (h0 : 0 ≤ α₁) (h12 : α₁ < α₂) :
    cstar (expo r s2) (hh r s2 α₂ τ) < cstar (expo r s2) (hh r s2 α₁ τ) := by
  apply cstar_strictAnti (expo_pos hr hs) (hh_pos hr hs h0 hτ0 hτ1)
  have hX := expo_pos hr hs
  have hm := mm_pos hr hs hτ1
  have : 0 < 1 - τ := by linarith
  have hd : α₁ * (1 - τ) * expo r s2 / τ < α₂ * (1 - τ) * expo r s2 / τ := by
    apply div_lt_div_of_pos_right _ hτ0
    apply mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h12 this) hX
  unfold hh
  exact mul_lt_mul_of_pos_right (by linarith) hm

/-- Table II: the optimal coupon rises with the tax rate. -/
theorem optimal_coupon_increasing_in_tau (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    {τ₁ τ₂ : ℝ} (h0 : 0 < τ₁) (h12 : τ₁ < τ₂) (h1 : τ₂ < 1) :
    cstar (expo r s2) (hh r s2 α τ₁) < cstar (expo r s2) (hh r s2 α τ₂) := by
  have hX := expo_pos hr hs
  have hτ₂0 : 0 < τ₂ := by linarith
  apply cstar_strictAnti hX (hh_pos hr hs hα hτ₂0 h1)
  -- h is decreasing in τ: both of its factors are positive and decreasing
  have hm : mm r s2 τ₂ < mm r s2 τ₁ := by
    unfold mm
    apply div_lt_div_of_pos_right _ (by linarith)
    apply rpow_lt_rpow (div_pos (mul_pos (by linarith) hX) (by positivity)).le _ hX
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right (by linarith) hX
  have hf : α * (1 - τ₂) * expo r s2 / τ₂ ≤ α * (1 - τ₁) * expo r s2 / τ₁ := by
    have : (1 - τ₂) / τ₂ ≤ (1 - τ₁) / τ₁ := by
      rw [div_le_div_iff₀ hτ₂0 h0]; nlinarith
    have e : ∀ t, α * (1 - t) * expo r s2 / t = α * expo r s2 * ((1 - t) / t) := by intro t; ring
    rw [e, e]; exact mul_le_mul_of_nonneg_left this (mul_nonneg hα hX.le)
  have hm2 := mm_pos hr hs h1
  have hpos : 0 < 1 + expo r s2 + α * (1 - τ₂) * expo r s2 / τ₂ := by
    have : 0 < 1 - τ₂ := by linarith
    positivity
  unfold hh
  calc (1 + expo r s2 + α * (1 - τ₂) * expo r s2 / τ₂) * mm r s2 τ₂
      < (1 + expo r s2 + α * (1 - τ₂) * expo r s2 / τ₂) * mm r s2 τ₁ :=
        mul_lt_mul_of_pos_left hm hpos
    _ ≤ (1 + expo r s2 + α * (1 - τ₁) * expo r s2 / τ₁) * mm r s2 τ₁ :=
        mul_le_mul_of_nonneg_right (by linarith) (mm_pos hr hs (by linarith)).le

end Optimum

/-! ## The default boundary (14): claims (a) to (f), p. 1222

(b) and (d) hold by inspection: `VBstar` has no argument for asset value or bankruptcy costs. -/

/-- (a) The default boundary is proportional to the coupon. -/
theorem VBstar_proportional (r s2 τ C c : ℝ) : VBstar r s2 τ (c * C) = c * VBstar r s2 τ C := by
  unfold VBstar; ring

/-- (c) It falls as the tax rate rises. -/
theorem VBstar_decreasing_in_tau {r s2 C τ₁ τ₂ : ℝ} (hr : 0 < r) (hs : 0 < s2) (hC : 0 < C)
    (h : τ₁ < τ₂) : VBstar r s2 τ₂ C < VBstar r s2 τ₁ C := by
  rw [VBstar_eq _ _ _ _ hr hs, VBstar_eq _ _ _ _ hr hs]
  apply div_lt_div_of_pos_right _ (by positivity)
  nlinarith

/-- (e) It falls as the riskless rate rises. -/
theorem VBstar_decreasing_in_r {s2 τ C r₁ r₂ : ℝ} (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C)
    (h0 : 0 < r₁) (h : r₁ < r₂) : VBstar r₂ s2 τ C < VBstar r₁ s2 τ C := by
  rw [VBstar_eq _ _ _ _ (by linarith) hs, VBstar_eq _ _ _ _ h0 hs]
  have : 0 < (1 - τ) * C := mul_pos (by linarith) hC
  exact div_lt_div_of_pos_left this (by positivity) (by linarith)

/-- (f) It falls as asset risk rises. -/
theorem VBstar_decreasing_in_risk {r τ C s₁ s₂ : ℝ} (hr : 0 < r) (hτ : τ < 1) (hC : 0 < C)
    (h0 : 0 < s₁) (h : s₁ < s₂) : VBstar r s₂ τ C < VBstar r s₁ τ C := by
  rw [VBstar_eq _ _ _ _ hr (by linarith), VBstar_eq _ _ _ _ hr h0]
  have : 0 < (1 - τ) * C := mul_pos (by linarith) hC
  exact div_lt_div_of_pos_left this (by positivity) (by linarith)


/-! ## Table II: the optimum depends on r and σ² only through X

With the coupon set at its optimum, write `b = 1 + α (1 - τ) / τ` and `φ(X) = (1 + b X) ^ (-1/X)`.
Then the default boundary is `V φ`, firm value is `V (1 + τ φ / (1 - τ))`, and debt value is
`V φ (b (1 + X) + (1 - α)(1 - τ)) / ((1 - τ)(1 + b X))`. None of these contains `r` or `σ²`
except through X. So in Table II the columns for σ² and r of the value rows are one claim
each, with opposite signs. -/

/-- `b = 1 + α (1 - τ) / τ`. -/
noncomputable def bb (α τ : ℝ) : ℝ := 1 + α * (1 - τ) / τ
/-- `φ(X) = (1 + b X) ^ (-1/X)`. -/
noncomputable def phi (b X : ℝ) : ℝ := (1 + b * X) ^ (-1 / X)

section Optimum2
variable {r s2 α τ : ℝ}

/-- The optimal coupon, (21). -/
noncomputable def Copt (r s2 α τ V : ℝ) : ℝ := V * cstar (expo r s2) (hh r s2 α τ)
/-- The default boundary at the optimal coupon, (25). -/
noncomputable def VBopt (r s2 α τ V : ℝ) : ℝ := VBstar r s2 τ (Copt r s2 α τ V)
/-- Firm value, debt value, equity value and leverage at the optimal coupon. -/
noncomputable def vopt (r s2 α τ V : ℝ) : ℝ := firmValue r s2 α τ (Copt r s2 α τ V) (VBopt r s2 α τ V) V
noncomputable def Dopt (r s2 α τ V : ℝ) : ℝ := debt r s2 α (Copt r s2 α τ V) (VBopt r s2 α τ V) V
noncomputable def Eopt (r s2 α τ V : ℝ) : ℝ := equity r s2 τ (Copt r s2 α τ V) (VBopt r s2 α τ V) V
noncomputable def Lopt (r s2 α τ V : ℝ) : ℝ := Dopt r s2 α τ V / vopt r s2 α τ V

lemma bb_pos (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) : 0 < bb α τ := by
  unfold bb; have : 0 ≤ α * (1 - τ) / τ := div_nonneg (mul_nonneg hα (by linarith)) hτ0.le
  linarith

lemma phi_pos {b X : ℝ} (hb : 0 < b) (hX : 0 < X) : 0 < phi b X := by
  unfold phi; exact rpow_pos_of_pos (by positivity) _

/-- The optimal coupon in closed form: `C* / V = r (1 + X) / ((1 - τ) X) · φ(X)`. -/
theorem cstar_formula (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    cstar (expo r s2) (hh r s2 α τ) =
      r * (1 + expo r s2) / ((1 - τ) * expo r s2) * phi (bb α τ) (expo r s2) := by
  obtain ⟨X, hXe⟩ : ∃ X, X = expo r s2 := ⟨_, rfl⟩
  have hX : 0 < X := hXe ▸ expo_pos hr hs
  have h1t : 0 < 1 - τ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - τ) * X / (r * (1 + X)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact div_pos (mul_pos h1t hX) (by positivity)
  have hb := bb_pos hα hτ0 hτ1
  have hm : mm r s2 τ = κ ^ X / (1 + X) := by unfold mm; rw [← hXe, ← hκ]
  have h1 : (1 + X) * hh r s2 α τ = (1 + bb α τ * X) * κ ^ X := by
    unfold hh; rw [← hXe, hm]; unfold bb; field_simp; ring
  unfold cstar phi
  rw [← hXe, h1, mul_rpow (by positivity) (rpow_pos_of_pos hκ0 _).le, ← rpow_mul hκ0.le,
    show X * (-1 / X) = -1 by field_simp, rpow_neg_one, hκ]
  field_simp

/-- At the optimum the default boundary is `V φ(X)`, equation (25). -/
theorem VBopt_eq (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (V : ℝ) :
    VBopt r s2 α τ V = V * phi (bb α τ) (expo r s2) := by
  have hX := expo_pos hr hs
  have h1t : 0 < 1 - τ := by linarith
  unfold VBopt Copt VBstar
  rw [cstar_formula hr hs hα hτ0 hτ1]
  field_simp

/-- At the optimal coupon the default boundary is strictly below asset value, so the firm is
solvent when the debt is issued. -/
theorem VBopt_lt_V (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {V : ℝ} (hV : 0 < V) : VBopt r s2 α τ V < V := by
  rw [VBopt_eq hr hs hα hτ0 hτ1]
  have hb := bb_pos hα hτ0 hτ1
  have hX := expo_pos hr hs
  have : phi (bb α τ) (expo r s2) < 1 := by
    unfold phi
    apply rpow_lt_one_of_one_lt_of_neg
    · nlinarith [mul_pos hb hX]
    · apply div_neg_of_neg_of_pos <;> linarith
  nlinarith

/-- At the optimum, firm value is `V + τ / (1 - τ) · V_B`. -/
theorem vopt_eq (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {V : ℝ} (hV : 0 < V) :
    vopt r s2 α τ V = V * (1 + τ / (1 - τ) * phi (bb α τ) (expo r s2)) := by
  have hX := expo_pos hr hs
  have h1t : 0 < 1 - τ := by linarith
  unfold vopt VBopt Copt
  rw [optimal_coupon_attained hr hs hα hτ0 hτ1 hV, cstar_formula hr hs hα hτ0 hτ1]
  field_simp

theorem vopt_eq_VBopt (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {V : ℝ} (hV : 0 < V) :
    vopt r s2 α τ V = V + τ / (1 - τ) * VBopt r s2 α τ V := by
  rw [vopt_eq hr hs hα hτ0 hτ1 hV, VBopt_eq hr hs hα hτ0 hτ1]; ring

/-- At the optimum, debt value in closed form. -/
theorem Dopt_eq (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {V : ℝ} (hV : 0 < V) :
    Dopt r s2 α τ V = V * phi (bb α τ) (expo r s2) *
      (bb α τ * (1 + expo r s2) + (1 - α) * (1 - τ)) / ((1 - τ) * (1 + bb α τ * expo r s2)) := by
  have hX := expo_pos hr hs
  have h1t : 0 < 1 - τ := by linarith
  have hh0 := hh_pos hr hs hα hτ0 hτ1
  have hc := cstar_pos hX hh0
  have hm := mm_pos hr hs hτ1
  have hb := bb_pos hα hτ0 hτ1
  have hfoc := cstar_foc hX hh0
  unfold Dopt VBopt Copt
  rw [debt_at_VBstar hr hs hτ1 (mul_pos hV hc) hV, mul_div_cancel_left₀ _ hV.ne']
  have hpow : cstar (expo r s2) (hh r s2 α τ) ^ expo r s2 = 1 / ((1 + expo r s2) * hh r s2 α τ) := by
    field_simp; linarith
  rw [hpow]
  have hratio : kk r s2 α τ * (1 / ((1 + expo r s2) * hh r s2 α τ)) =
      (1 + expo r s2 - (1 - α) * (1 - τ) * expo r s2) / ((1 + expo r s2) * (1 + bb α τ * expo r s2)) := by
    unfold kk hh bb; field_simp; ring
  rw [hratio, cstar_formula hr hs hα hτ0 hτ1]
  unfold bb; field_simp; ring

/-- The reduction: with `α`, `τ` and `V` fixed, the default boundary, firm value, debt value,
equity value and leverage at the optimum are the same for any two pairs `(r, σ²)` with the
same `X = 2r/σ²`. -/
theorem depends_only_on_X {r' s2' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hr' : 0 < r') (hs' : 0 < s2')
    (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) {V : ℝ} (hV : 0 < V)
    (hX : expo r s2 = expo r' s2') :
    VBopt r s2 α τ V = VBopt r' s2' α τ V ∧ vopt r s2 α τ V = vopt r' s2' α τ V ∧
    Dopt r s2 α τ V = Dopt r' s2' α τ V ∧ Eopt r s2 α τ V = Eopt r' s2' α τ V ∧
    Lopt r s2 α τ V = Lopt r' s2' α τ V := by
  have hV' := VBopt_eq hr hs hα hτ0 hτ1 V
  have hV'' := VBopt_eq hr' hs' hα hτ0 hτ1 V
  have hv := vopt_eq hr hs hα hτ0 hτ1 hV
  have hv' := vopt_eq hr' hs' hα hτ0 hτ1 hV
  have hD := Dopt_eq hr hs hα hτ0 hτ1 hV
  have hD' := Dopt_eq hr' hs' hα hτ0 hτ1 hV
  have hE : ∀ a b, Eopt a b α τ V = vopt a b α τ V - Dopt a b α τ V := by
    intro a b; unfold Eopt vopt Dopt; rw [firm_eq_debt_add_equity]; ring
  refine ⟨by rw [hV', hV'', hX], by rw [hv, hv', hX], by rw [hD, hD', hX], ?_, ?_⟩
  · rw [hE, hE, hv, hv', hD, hD', hX]
  · unfold Lopt; rw [hv, hv', hD, hD', hX]

end Optimum2

/-! ## Table II: the rows for V_B* and v*

One fact does most of the work: `φ(X)` rises with X. Its proof uses Bernoulli's inequality
`(1 + s) ^ q > 1 + q s` for `q > 1`. -/

/-- `φ` is strictly increasing in X. -/
theorem phi_strictMono {b x y : ℝ} (hb : 0 < b) (hx : 0 < x) (hxy : x < y) : phi b x < phi b y := by
  have hy : 0 < y := by linarith
  have hq : 1 < y / x := by rw [one_lt_div hx]; exact hxy
  have hs : b * x ≠ 0 := by positivity
  -- Bernoulli: 1 + (y/x)(b x) < (1 + b x) ^ (y/x)
  have hB := one_add_mul_self_lt_rpow_one_add (by nlinarith : (-1 : ℝ) ≤ b * x) hs hq
  rw [show y / x * (b * x) = b * y by field_simp] at hB
  have p1 : 0 < 1 + b * y := by positivity
  have p2 : 0 < 1 + b * x := by positivity
  -- raise both sides to 1/y
  have h2 : (1 + b * y) ^ (1 / y) < (1 + b * x) ^ (1 / x) := by
    have := rpow_lt_rpow p1.le hB (by positivity : 0 < 1 / y)
    rwa [← rpow_mul p2.le, show y / x * (1 / y) = 1 / x by field_simp] at this
  unfold phi
  rw [show -1 / x = -(1 / x) by ring, show -1 / y = -(1 / y) by ring, rpow_neg p2.le, rpow_neg p1.le]
  exact inv_strictAnti₀ (rpow_pos_of_pos p1 _) h2

/-- `φ` is strictly decreasing in b. -/
theorem phi_strictAnti_b {b₁ b₂ X : ℝ} (hb : 0 < b₁) (h12 : b₁ < b₂) (hX : 0 < X) :
    phi b₂ X < phi b₁ X := by
  unfold phi
  have p1 : 0 < 1 + b₁ * X := by positivity
  have p2 : 0 < 1 + b₂ * X := by nlinarith
  rw [rpow_def_of_pos p1, rpow_def_of_pos p2, exp_lt_exp]
  have hl : log (1 + b₁ * X) < log (1 + b₂ * X) := log_lt_log p1 (by nlinarith)
  have hneg : -1 / X < 0 := by apply div_neg_of_neg_of_pos <;> linarith
  nlinarith

lemma expo_strictAnti_s2 {r s₁ s₂ : ℝ} (hr : 0 < r) (h0 : 0 < s₁) (h : s₁ < s₂) :
    expo r s₂ < expo r s₁ := by
  unfold expo; exact div_lt_div_of_pos_left (by positivity) h0 h

lemma expo_strictMono_r {s r₁ r₂ : ℝ} (hs : 0 < s) (h : r₁ < r₂) : expo r₁ s < expo r₂ s := by
  unfold expo; exact div_lt_div_of_pos_right (by linarith) hs

lemma bb_strictMono_alpha {τ α₁ α₂ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (h : α₁ < α₂) :
    bb α₁ τ < bb α₂ τ := by
  unfold bb
  have : α₁ * (1 - τ) / τ < α₂ * (1 - τ) / τ :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h (by linarith)) hτ0
  linarith

lemma bb_strictAnti_tau {α τ₁ τ₂ : ℝ} (hα : 0 < α) (h0 : 0 < τ₁) (h : τ₁ < τ₂) :
    bb α τ₂ < bb α τ₁ := by
  unfold bb
  have h2 : 0 < τ₂ := by linarith
  have : α * (1 - τ₂) / τ₂ < α * (1 - τ₁) / τ₁ := by
    rw [div_lt_div_iff₀ h2 h0]; nlinarith
  linarith

section TableII
variable {V : ℝ}

/-- Table II, row V_B*, column σ²: the default boundary falls as risk rises. -/
theorem VBopt_decreasing_in_risk {r α τ s₁ s₂ : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hV : 0 < V) (h0 : 0 < s₁) (h : s₁ < s₂) :
    VBopt r s₂ α τ V < VBopt r s₁ α τ V := by
  rw [VBopt_eq hr (by linarith) hα hτ0 hτ1, VBopt_eq hr h0 hα hτ0 hτ1]
  exact mul_lt_mul_of_pos_left
    (phi_strictMono (bb_pos hα hτ0 hτ1) (expo_pos hr (by linarith)) (expo_strictAnti_s2 hr h0 h)) hV

/-- Table II, row V_B*, column r: the default boundary rises with the riskless rate. -/
theorem VBopt_increasing_in_r {s2 α τ r₁ r₂ : ℝ} (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hV : 0 < V) (h0 : 0 < r₁) (h : r₁ < r₂) :
    VBopt r₁ s2 α τ V < VBopt r₂ s2 α τ V := by
  rw [VBopt_eq h0 hs hα hτ0 hτ1, VBopt_eq (by linarith) hs hα hτ0 hτ1]
  exact mul_lt_mul_of_pos_left
    (phi_strictMono (bb_pos hα hτ0 hτ1) (expo_pos h0 hs) (expo_strictMono_r hs h)) hV

/-- Table II, row V_B*, column α: the default boundary falls as bankruptcy costs rise. -/
theorem VBopt_decreasing_in_alpha {r s2 τ α₁ α₂ : ℝ} (hr : 0 < r) (hs : 0 < s2) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hV : 0 < V) (h0 : 0 ≤ α₁) (h : α₁ < α₂) :
    VBopt r s2 α₂ τ V < VBopt r s2 α₁ τ V := by
  rw [VBopt_eq hr hs (by linarith) hτ0 hτ1, VBopt_eq hr hs h0 hτ0 hτ1]
  exact mul_lt_mul_of_pos_left
    (phi_strictAnti_b (bb_pos h0 hτ0 hτ1) (bb_strictMono_alpha hτ0 hτ1 h) (expo_pos hr hs)) hV

/-- Table II, row V_B*, column τ: the default boundary rises with the tax rate when
bankruptcy costs are positive. -/
theorem VBopt_increasing_in_tau {r s2 α τ₁ τ₂ : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 < α)
    (hV : 0 < V) (h0 : 0 < τ₁) (h : τ₁ < τ₂) (h1 : τ₂ < 1) :
    VBopt r s2 α τ₁ V < VBopt r s2 α τ₂ V := by
  rw [VBopt_eq hr hs hα.le h0 (by linarith), VBopt_eq hr hs hα.le (by linarith) h1]
  exact mul_lt_mul_of_pos_left
    (phi_strictAnti_b (bb_pos hα.le (by linarith) h1) (bb_strictAnti_tau hα h0 h) (expo_pos hr hs)) hV

/-- With no bankruptcy costs, the optimal default boundary does not depend on the tax rate. -/
theorem VBopt_tau_free_when_no_bankruptcy_cost {r s2 τ₁ τ₂ : ℝ} (hr : 0 < r) (hs : 0 < s2)
    (h0 : 0 < τ₁) (h1 : τ₁ < 1) (h0' : 0 < τ₂) (h1' : τ₂ < 1) :
    VBopt r s2 0 τ₁ V = VBopt r s2 0 τ₂ V := by
  rw [VBopt_eq hr hs le_rfl h0 h1, VBopt_eq hr hs le_rfl h0' h1']
  unfold bb; simp

/-- Table II, row v*, column σ²: maximal firm value falls as risk rises. -/
theorem vopt_decreasing_in_risk {r α τ s₁ s₂ : ℝ} (hr : 0 < r) (hα : 0 ≤ α) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hV : 0 < V) (h0 : 0 < s₁) (h : s₁ < s₂) :
    vopt r s₂ α τ V < vopt r s₁ α τ V := by
  rw [vopt_eq_VBopt hr (by linarith) hα hτ0 hτ1 hV, vopt_eq_VBopt hr h0 hα hτ0 hτ1 hV]
  have := VBopt_decreasing_in_risk hr hα hτ0 hτ1 hV h0 h
  have : 0 < τ / (1 - τ) := div_pos hτ0 (by linarith)
  nlinarith

/-- Table II, row v*, column r: maximal firm value rises with the riskless rate. -/
theorem vopt_increasing_in_r {s2 α τ r₁ r₂ : ℝ} (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hV : 0 < V) (h0 : 0 < r₁) (h : r₁ < r₂) :
    vopt r₁ s2 α τ V < vopt r₂ s2 α τ V := by
  rw [vopt_eq_VBopt h0 hs hα hτ0 hτ1 hV, vopt_eq_VBopt (by linarith) hs hα hτ0 hτ1 hV]
  have := VBopt_increasing_in_r hs hα hτ0 hτ1 hV h0 h
  have : 0 < τ / (1 - τ) := div_pos hτ0 (by linarith)
  nlinarith

/-- Table II, row v*, column α: maximal firm value falls as bankruptcy costs rise. -/
theorem vopt_decreasing_in_alpha {r s2 τ α₁ α₂ : ℝ} (hr : 0 < r) (hs : 0 < s2) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hV : 0 < V) (h0 : 0 ≤ α₁) (h : α₁ < α₂) :
    vopt r s2 α₂ τ V < vopt r s2 α₁ τ V := by
  rw [vopt_eq_VBopt hr hs (by linarith) hτ0 hτ1 hV, vopt_eq_VBopt hr hs h0 hτ0 hτ1 hV]
  have := VBopt_decreasing_in_alpha hr hs hτ0 hτ1 hV h0 h
  have : 0 < τ / (1 - τ) := div_pos hτ0 (by linarith)
  nlinarith

/-- Table II, row v*, column τ: maximal firm value rises with the tax rate, also when
bankruptcy costs are zero. -/
theorem vopt_increasing_in_tau {r s2 α τ₁ τ₂ : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hV : 0 < V) (h0 : 0 < τ₁) (h : τ₁ < τ₂) (h1 : τ₂ < 1) :
    vopt r s2 α τ₁ V < vopt r s2 α τ₂ V := by
  have h2 : 0 < τ₂ := by linarith
  rw [vopt_eq_VBopt hr hs hα h0 (by linarith) hV, vopt_eq_VBopt hr hs hα h2 h1 hV]
  have hVB : VBopt r s2 α τ₁ V ≤ VBopt r s2 α τ₂ V := by
    rcases hα.eq_or_lt with e | hpos
    · rw [← e]; exact (VBopt_tau_free_when_no_bankruptcy_cost hr hs h0 (by linarith) h2 h1).le
    · exact (VBopt_increasing_in_tau hr hs hpos hV h0 h h1).le
  have hVB0 : 0 < VBopt r s2 α τ₁ V := by
    rw [VBopt_eq hr hs hα h0 (by linarith)]
    exact mul_pos hV (phi_pos (bb_pos hα h0 (by linarith)) (expo_pos hr hs))
  have hfrac : τ₁ / (1 - τ₁) < τ₂ / (1 - τ₂) := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have : 0 < τ₁ / (1 - τ₁) := div_pos h0 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hVB (div_pos h2 (by linarith : (0:ℝ) < 1 - τ₂)).le]


/-- With no bankruptcy costs, equity value at the optimum is `V (1 - φ (2 + X) / (1 + X))`. -/
theorem Eopt_no_bankruptcy_cost {r s2 τ V : ℝ} (hr : 0 < r) (hs : 0 < s2) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) :
    Eopt r s2 0 τ V = V * (1 - phi 1 (expo r s2) * (2 + expo r s2) / (1 + expo r s2)) := by
  have hX := expo_pos hr hs
  have h1t : 0 < 1 - τ := by linarith
  have hE : Eopt r s2 0 τ V = vopt r s2 0 τ V - Dopt r s2 0 τ V := by
    unfold Eopt vopt Dopt; rw [firm_eq_debt_add_equity]; ring
  have hb : bb 0 τ = 1 := by unfold bb; simp
  rw [hE, vopt_eq hr hs le_rfl hτ0 hτ1 hV, Dopt_eq hr hs le_rfl hτ0 hτ1 hV, hb]
  field_simp
  ring

/-- Table II, footnote a, for equity: with no bankruptcy costs, equity value at the optimum does
not depend on the tax rate. -/
theorem Eopt_tau_free_when_no_bankruptcy_cost {r s2 τ₁ τ₂ V : ℝ} (hr : 0 < r) (hs : 0 < s2)
    (h0 : 0 < τ₁) (h1 : τ₁ < 1) (h0' : 0 < τ₂) (h1' : τ₂ < 1) (hV : 0 < V) :
    Eopt r s2 0 τ₁ V = Eopt r s2 0 τ₂ V := by
  rw [Eopt_no_bankruptcy_cost hr hs h0 h1 hV, Eopt_no_bankruptcy_cost hr hs h0' h1' hV]

end TableII

end Leland

/-! ## Audit: every theorem above depends only on Lean's standard axioms -/
#print axioms Leland.equity_nonneg
#print axioms Leland.equity_le_at_VBstar
#print axioms Leland.optimal_coupon
#print axioms Leland.optimal_coupon_attained
#print axioms Leland.debt_capacity
#print axioms Leland.optimal_coupon_below_capacity
#print axioms Leland.optimal_coupon_decreasing_in_alpha
#print axioms Leland.optimal_coupon_increasing_in_tau
#print axioms Leland.VBstar_decreasing_in_risk
#print axioms Leland.depends_only_on_X
#print axioms Leland.Dopt_eq
#print axioms Leland.VBopt_decreasing_in_risk
#print axioms Leland.VBopt_increasing_in_r
#print axioms Leland.VBopt_decreasing_in_alpha
#print axioms Leland.VBopt_increasing_in_tau
#print axioms Leland.VBopt_tau_free_when_no_bankruptcy_cost
#print axioms Leland.vopt_decreasing_in_risk
#print axioms Leland.vopt_increasing_in_r
#print axioms Leland.vopt_decreasing_in_alpha
#print axioms Leland.vopt_increasing_in_tau
#print axioms Leland.Eopt_tau_free_when_no_bankruptcy_cost
#print axioms Leland.debt_capacity_attained
#print axioms Leland.VBopt_lt_V
