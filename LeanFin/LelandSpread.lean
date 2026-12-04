import LeanFin.LelandDebtSigns

/-!
# Leland (1994): the yield spread at the optimum and the riskless rate

The yield on the debt is the coupon divided by the value of the debt. The yield spread is the
yield minus the riskless rate. At the optimal coupon the spread has a closed form,

  `R* - r = (σ²/2) (1 + τ b X) / (c₀ + b X)`,  `X = 2r/σ²`, `b = 1 + α(1-τ)/τ`, `c₀ = 1 + (1-τ) b`.

Holding asset variance fixed, the spread falls strictly as the riskless rate rises whenever the
bankruptcy cost fraction `α` is below one. When `α = 1` the spread equals `τ σ²/2` and does not
depend on the riskless rate at all. This is the entry for the yield spread in the riskless rate
column of Leland's Table II.
-/

namespace Leland

open Real

section
variable {r s2 α τ V : ℝ}

/-- The yield spread at the optimal coupon: coupon over debt value, minus the riskless rate. -/
noncomputable def spreadOpt (r s2 α τ V : ℝ) : ℝ := Copt r s2 α τ V / Dopt r s2 α τ V - r

/-- The closed form of the spread, written in `X = 2r/σ²` and `b`. -/
noncomputable def spreadForm (s2 α τ X : ℝ) : ℝ :=
  s2 / 2 * (1 + τ * bb α τ * X) / (1 + (1 - τ) * bb α τ + bb α τ * X)

/-- The optimal coupon in closed form: `C* = V φ (r + σ²/2) / (1 - τ)`. -/
theorem Copt_eq (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (V : ℝ) :
    Copt r s2 α τ V = V * phi (bb α τ) (expo r s2) * (r + s2 / 2) / (1 - τ) := by
  have h1t : 0 < 1 - τ := by linarith
  have h2 : 0 < r + s2 / 2 := by positivity
  have h := VBopt_eq hr hs hα hτ0 hτ1 V
  unfold VBopt at h
  rw [VBstar_eq r s2 τ _ hr hs] at h
  rw [← h]
  field_simp

/-- The identity that ties `b` to `α`: `α (1 - τ) = (b - 1) τ`. -/
lemma bb_identity (hτ0 : 0 < τ) : α * (1 - τ) = (bb α τ - 1) * τ := by
  unfold bb; field_simp; ring

/-- **The yield spread in closed form.** -/
theorem spreadOpt_eq (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) :
    spreadOpt r s2 α τ V = spreadForm s2 α τ (expo r s2) := by
  have hX := expo_pos hr hs
  have hb := bb_pos hα hτ0 hτ1
  have hφ := phi_pos hb hX
  have h1t : 0 < 1 - τ := by linarith
  have hbX : 0 < 1 + bb α τ * expo r s2 := by positivity
  have hid : bb α τ * (1 + expo r s2) + (1 - α) * (1 - τ) =
      1 + (1 - τ) * bb α τ + bb α τ * expo r s2 := by
    have := bb_identity (α := α) hτ0
    nlinarith
  have hden : 0 < 1 + (1 - τ) * bb α τ + bb α τ * expo r s2 := by positivity
  have hrX : r = s2 / 2 * expo r s2 := by unfold expo; field_simp
  unfold spreadOpt spreadForm
  rw [Copt_eq hr hs hα hτ0 hτ1 V, Dopt_eq hr hs hα hτ0 hτ1 hV, hid]
  have hquot : V * phi (bb α τ) (expo r s2) * (r + s2 / 2) / (1 - τ) /
      (V * phi (bb α τ) (expo r s2) * (1 + (1 - τ) * bb α τ + bb α τ * expo r s2) /
        ((1 - τ) * (1 + bb α τ * expo r s2))) =
      (r + s2 / 2) * (1 + bb α τ * expo r s2) /
        (1 + (1 - τ) * bb α τ + bb α τ * expo r s2) := by
    field_simp
  rw [hquot, div_sub' hden.ne', div_left_inj₀ hden.ne']
  generalize expo r s2 = X at hrX ⊢
  subst hrX
  ring

/-- The constant that signs the effect: `1 - τ c₀ = (1 - τ)² (1 - α)`. -/
lemma one_sub_tau_c0 (hτ0 : 0 < τ) :
    1 - τ * (1 + (1 - τ) * bb α τ) = (1 - τ) ^ 2 * (1 - α) := by
  have := bb_identity (α := α) hτ0
  nlinarith

/-- The closed form is strictly decreasing in `X` when `α < 1`. -/
theorem spreadForm_strictAnti (hs : 0 < s2) (hα : 0 ≤ α) (hα1 : α < 1) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) {X₁ X₂ : ℝ} (h1 : 0 < X₁) (h12 : X₁ < X₂) :
    spreadForm s2 α τ X₂ < spreadForm s2 α τ X₁ := by
  have hb := bb_pos hα hτ0 hτ1
  have h1t : 0 < 1 - τ := by linarith
  have h2 : 0 < X₂ := h1.trans h12
  have hd1 : 0 < 1 + (1 - τ) * bb α τ + bb α τ * X₁ := by positivity
  have hd2 : 0 < 1 + (1 - τ) * bb α τ + bb α τ * X₂ := by positivity
  have hk : 0 < 1 - τ * (1 + (1 - τ) * bb α τ) := by
    rw [one_sub_tau_c0 hτ0]; have : 0 < 1 - α := by linarith
    positivity
  unfold spreadForm
  rw [div_lt_div_iff₀ hd2 hd1]
  have hcross : (1 + τ * bb α τ * X₁) * (1 + (1 - τ) * bb α τ + bb α τ * X₂) -
      (1 + τ * bb α τ * X₂) * (1 + (1 - τ) * bb α τ + bb α τ * X₁) =
      bb α τ * (X₂ - X₁) * (1 - τ * (1 + (1 - τ) * bb α τ)) := by ring
  have hpos : 0 < bb α τ * (X₂ - X₁) * (1 - τ * (1 + (1 - τ) * bb α τ)) := by
    have : 0 < X₂ - X₁ := by linarith
    positivity
  have hs2 : 0 < s2 / 2 := by positivity
  nlinarith [mul_pos hs2 hpos]

/-- **Table II, yield spread, riskless rate column.** Holding asset variance fixed, the yield
spread at the optimum falls strictly as the riskless rate rises, when `α < 1`. -/
theorem spreadOpt_decreasing_in_rate {r₁ r₂ : ℝ} (hr1 : 0 < r₁) (h12 : r₁ < r₂) (hs : 0 < s2)
    (hα : 0 ≤ α) (hα1 : α < 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    spreadOpt r₂ s2 α τ V < spreadOpt r₁ s2 α τ V := by
  have hr2 : 0 < r₂ := hr1.trans h12
  rw [spreadOpt_eq hr1 hs hα hτ0 hτ1 hV, spreadOpt_eq hr2 hs hα hτ0 hτ1 hV]
  have hX : expo r₁ s2 < expo r₂ s2 := by
    unfold expo; gcongr
  exact spreadForm_strictAnti hs hα hα1 hτ0 hτ1 (expo_pos hr1 hs) hX

/-- **The boundary case.** When all value is lost in bankruptcy (`α = 1`), the yield spread at
the optimum equals `τ σ² / 2`. It does not depend on the riskless rate. -/
theorem spreadOpt_alpha_one (hr : 0 < r) (hs : 0 < s2) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    spreadOpt r s2 1 τ V = τ * s2 / 2 := by
  rw [spreadOpt_eq hr hs zero_le_one hτ0 hτ1 hV]
  have hX := expo_pos hr hs
  have hb : bb 1 τ = 1 / τ := by unfold bb; field_simp; ring
  unfold spreadForm
  rw [hb]
  have hden : 0 < 1 + (1 - τ) * (1 / τ) + 1 / τ * expo r s2 := by
    have h1t : 0 < 1 - τ := by linarith
    positivity
  rw [div_eq_iff hden.ne']
  field_simp
  ring

/-- The spread at the optimum is strictly positive. -/
theorem spreadOpt_pos (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) : 0 < spreadOpt r s2 α τ V := by
  rw [spreadOpt_eq hr hs hα hτ0 hτ1 hV]
  have hX := expo_pos hr hs
  have hb := bb_pos hα hτ0 hτ1
  have h1t : 0 < 1 - τ := by linarith
  unfold spreadForm
  positivity

end

end Leland

#print axioms Leland.spreadOpt_eq
#print axioms Leland.spreadOpt_decreasing_in_rate
#print axioms Leland.spreadOpt_alpha_one
