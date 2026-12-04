import LeanFin.LelandForms

/-!
# Leland (1994), Table II: the remaining signs

This file proves the entries of Table II that are not proved in `Leland.lean`,
`LelandLeverage.lean`, `LelandDebtSigns.lean` and `LelandSpread.lean`. The coupon as a function
of asset risk is not a single sign and is treated in `LelandCouponRisk.lean`.

| Variable | σ² | r | α | τ |
|---|---|---|---|---|
| Coupon | | here | | |
| Debt | | | here | here |
| Leverage | | | here | here |
| Yield | here | here | here | here |
| Yield spread | here | | here | here |
| Equity | here | here | here | here |

Each proof first writes the quantity in closed form and then applies a comparison from
`LelandForms.lean`.
-/

namespace Leland
open Real

section
variable {r s2 α τ V : ℝ}

/-! ### Closed forms -/

lemma bb_antitone_tau {τ₁ τ₂ : ℝ} (hα : 0 ≤ α) (h0 : 0 < τ₁) (h : τ₁ < τ₂) :
    bb α τ₂ ≤ bb α τ₁ := by
  rcases hα.eq_or_lt with h' | h'
  · subst h'; unfold bb; simp
  · exact (bb_strictAnti_tau h' h0 h).le

theorem Dopt_eq_Dform (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) : Dopt r s2 α τ V = V * Dform (bb α τ) τ (expo r s2) := by
  have hid : bb α τ * (1 + expo r s2) + (1 - α) * (1 - τ) =
      1 + (1 - τ) * bb α τ + bb α τ * expo r s2 := by
    have := bb_identity (α := α) hτ0
    nlinarith
  rw [Dopt_eq hr hs hα hτ0 hτ1 hV, hid]
  unfold Dform; ring

/-- Equity at the optimum in closed form. -/
theorem Eopt_eq (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) : Eopt r s2 α τ V = V * (1 - Gform (bb α τ) (expo r s2)) := by
  have hX := expo_pos hr hs
  have hb := bb_pos hα hτ0 hτ1
  have h1t : 0 < 1 - τ := by linarith
  have hy : 0 < 1 + bb α τ * expo r s2 := by positivity
  have hE : Eopt r s2 α τ V = vopt r s2 α τ V - Dopt r s2 α τ V := by
    unfold Eopt vopt Dopt; rw [firm_eq_debt_add_equity]; ring
  rw [hE, vopt_eq hr hs hα hτ0 hτ1 hV, Dopt_eq_Dform hr hs hα hτ0 hτ1 hV]
  unfold Dform Gform
  field_simp
  ring

/-- Equity at the optimum is strictly positive. -/
theorem Eopt_pos (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) : 0 < Eopt r s2 α τ V := by
  have hX := expo_pos hr hs
  have hb := bb_pos hα hτ0 hτ1
  rw [Eopt_eq hr hs hα hτ0 hτ1 hV]
  apply mul_pos hV
  have := phi_mul_lt hb hX
  unfold Gform
  rw [sub_pos, div_lt_one (by positivity)]
  exact this

/-- The yield on the debt at the optimum: coupon over debt value. -/
noncomputable def yieldOpt (r s2 α τ V : ℝ) : ℝ := Copt r s2 α τ V / Dopt r s2 α τ V

lemma spreadOpt_eq_yield : spreadOpt r s2 α τ V = yieldOpt r s2 α τ V - r := rfl

/-- The yield in closed form. -/
theorem yieldOpt_eq (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) :
    yieldOpt r s2 α τ V = (r + s2 / 2) * Yform (bb α τ) τ (expo r s2) := by
  have hX := expo_pos hr hs
  have hb := bb_pos hα hτ0 hτ1
  have hφ := phi_pos hb hX
  have h1t : 0 < 1 - τ := by linarith
  have hbX : 0 < 1 + bb α τ * expo r s2 := by positivity
  have hden : 0 < 1 + (1 - τ) * bb α τ + bb α τ * expo r s2 := by positivity
  unfold yieldOpt
  rw [Copt_eq hr hs hα hτ0 hτ1 V, Dopt_eq_Dform hr hs hα hτ0 hτ1 hV]
  unfold Dform Yform
  field_simp

/-- The spread written in `s = σ²/2` and `r`. -/
theorem spreadOpt_eq_s (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) :
    spreadOpt r s2 α τ V = s2 / 2 * (s2 / 2 + τ * bb α τ * r)
      / ((1 + (1 - τ) * bb α τ) * (s2 / 2) + bb α τ * r) := by
  have hb := bb_pos hα hτ0 hτ1
  have h1t : 0 < 1 - τ := by linarith
  have hX := expo_pos hr hs
  have hden : 0 < 1 + (1 - τ) * bb α τ + bb α τ * expo r s2 := by positivity
  have hden2 : 0 < (1 + (1 - τ) * bb α τ) * (s2 / 2) + bb α τ * r := by positivity
  rw [spreadOpt_eq hr hs hα hτ0 hτ1 hV]
  unfold spreadForm
  rw [div_eq_div_iff hden.ne' hden2.ne']
  unfold expo
  field_simp

/-! ### The bankruptcy cost column -/

/-- Table II: optimal debt falls as the bankruptcy cost rises. -/
theorem Dopt_decreasing_in_alpha {α' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hαα : α < α') (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Dopt r s2 α' τ V < Dopt r s2 α τ V := by
  rw [Dopt_eq_Dform hr hs (hα.trans hαα.le) hτ0 hτ1 hV, Dopt_eq_Dform hr hs hα hτ0 hτ1 hV]
  exact mul_lt_mul_of_pos_left
    (Dform_strictAnti_b (bb_pos hα hτ0 hτ1) (bb_strictMono_alpha hτ0 hτ1 hαα) hτ0 hτ1
      (expo_pos hr hs)) hV

/-- Table II: optimal leverage falls as the bankruptcy cost rises. -/
theorem Lopt_decreasing_in_alpha {α' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hαα : α < α') (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Lopt r s2 α' τ V < Lopt r s2 α τ V := by
  rw [Lopt_eq hr hs (hα.trans hαα.le) hτ0 hτ1 hV, Lopt_eq hr hs hα hτ0 hτ1 hV]
  exact Lform_strictAnti_b (bb_pos hα hτ0 hτ1) (bb_strictMono_alpha hτ0 hτ1 hαα) hτ0 hτ1
    (expo_pos hr hs)

/-- Table II: the yield falls as the bankruptcy cost rises. -/
theorem yieldOpt_decreasing_in_alpha {α' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hαα : α < α') (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    yieldOpt r s2 α' τ V < yieldOpt r s2 α τ V := by
  rw [yieldOpt_eq hr hs (hα.trans hαα.le) hτ0 hτ1 hV, yieldOpt_eq hr hs hα hτ0 hτ1 hV]
  exact mul_lt_mul_of_pos_left
    (Yform_strictAnti_b (bb_pos hα hτ0 hτ1) (bb_strictMono_alpha hτ0 hτ1 hαα) hτ1
      (expo_pos hr hs)) (by positivity)

/-- Table II: the yield spread falls as the bankruptcy cost rises. -/
theorem spreadOpt_decreasing_in_alpha {α' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hαα : α < α') (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    spreadOpt r s2 α' τ V < spreadOpt r s2 α τ V := by
  rw [spreadOpt_eq_yield, spreadOpt_eq_yield]
  linarith [yieldOpt_decreasing_in_alpha hr hs hα hαα hτ0 hτ1 hV]

/-- Table II: equity rises as the bankruptcy cost rises. -/
theorem Eopt_increasing_in_alpha {α' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hαα : α < α') (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Eopt r s2 α τ V < Eopt r s2 α' τ V := by
  rw [Eopt_eq hr hs (hα.trans hαα.le) hτ0 hτ1 hV, Eopt_eq hr hs hα hτ0 hτ1 hV]
  have := Gform_strictAnti_b (bb_pos hα hτ0 hτ1) (bb_strictMono_alpha hτ0 hτ1 hαα)
    (expo_pos hr hs)
  exact mul_lt_mul_of_pos_left (by linarith) hV

/-! ### The tax rate column -/

/-- Table II: optimal debt rises with the tax rate. -/
theorem Dopt_increasing_in_tau {τ' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hτ0 : 0 < τ) (hττ : τ < τ') (hτ1 : τ' < 1) (hV : 0 < V) :
    Dopt r s2 α τ V < Dopt r s2 α τ' V := by
  have hτ0' : 0 < τ' := hτ0.trans hττ
  have hX := expo_pos hr hs
  have hb' := bb_pos hα hτ0' hτ1
  rw [Dopt_eq_Dform hr hs hα hτ0 (hττ.trans hτ1) hV, Dopt_eq_Dform hr hs hα hτ0' hτ1 hV]
  apply mul_lt_mul_of_pos_left _ hV
  have step1 : Dform (bb α τ) τ (expo r s2) ≤ Dform (bb α τ') τ (expo r s2) := by
    rcases (bb_antitone_tau hα hτ0 hττ).eq_or_lt with h | h
    · rw [h]
    · exact (Dform_strictAnti_b hb' h hτ0 (hττ.trans hτ1) hX).le
  exact lt_of_le_of_lt step1 (Dform_strictMono_tau hb' hττ hτ1 hX)

/-- Table II: optimal leverage rises with the tax rate. -/
theorem Lopt_increasing_in_tau {τ' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hτ0 : 0 < τ) (hττ : τ < τ') (hτ1 : τ' < 1) (hV : 0 < V) :
    Lopt r s2 α τ V < Lopt r s2 α τ' V := by
  have hτ0' : 0 < τ' := hτ0.trans hττ
  have hX := expo_pos hr hs
  have hb' := bb_pos hα hτ0' hτ1
  rw [Lopt_eq hr hs hα hτ0 (hττ.trans hτ1) hV, Lopt_eq hr hs hα hτ0' hτ1 hV]
  have step1 : Lform (bb α τ) τ (expo r s2) ≤ Lform (bb α τ') τ (expo r s2) := by
    rcases (bb_antitone_tau hα hτ0 hττ).eq_or_lt with h | h
    · rw [h]
    · exact (Lform_strictAnti_b hb' h hτ0 (hττ.trans hτ1) hX).le
  exact lt_of_le_of_lt step1 (Lform_strictMono_tau hb' hτ0 hττ hτ1 hX)

/-- Table II: the yield rises with the tax rate. -/
theorem yieldOpt_increasing_in_tau {τ' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hτ0 : 0 < τ) (hττ : τ < τ') (hτ1 : τ' < 1) (hV : 0 < V) :
    yieldOpt r s2 α τ V < yieldOpt r s2 α τ' V := by
  have hτ0' : 0 < τ' := hτ0.trans hττ
  rw [yieldOpt_eq hr hs hα hτ0 (hττ.trans hτ1) hV, yieldOpt_eq hr hs hα hτ0' hτ1 hV]
  exact mul_lt_mul_of_pos_left
    (Yform_lt_of_tau (bb_pos hα hτ0' hτ1) (bb_antitone_tau hα hτ0 hττ) hττ hτ1 (expo_pos hr hs))
    (by positivity)

/-- Table II: the yield spread rises with the tax rate. -/
theorem spreadOpt_increasing_in_tau {τ' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α)
    (hτ0 : 0 < τ) (hττ : τ < τ') (hτ1 : τ' < 1) (hV : 0 < V) :
    spreadOpt r s2 α τ V < spreadOpt r s2 α τ' V := by
  rw [spreadOpt_eq_yield, spreadOpt_eq_yield]
  linarith [yieldOpt_increasing_in_tau hr hs hα hτ0 hττ hτ1 hV]

/-- Table II: equity falls as the tax rate rises, when the bankruptcy cost is positive. With no
bankruptcy cost equity does not depend on the tax rate
(`Eopt_tau_free_when_no_bankruptcy_cost`). -/
theorem Eopt_decreasing_in_tau {τ' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα : 0 < α)
    (hτ0 : 0 < τ) (hττ : τ < τ') (hτ1 : τ' < 1) (hV : 0 < V) :
    Eopt r s2 α τ' V < Eopt r s2 α τ V := by
  have hτ0' : 0 < τ' := hτ0.trans hττ
  rw [Eopt_eq hr hs hα.le hτ0 (hττ.trans hτ1) hV, Eopt_eq hr hs hα.le hτ0' hτ1 hV]
  have := Gform_strictAnti_b (bb_pos hα.le hτ0' hτ1) (bb_strictAnti_tau hα hτ0 hττ)
    (expo_pos hr hs)
  exact mul_lt_mul_of_pos_left (by linarith) hV

/-! ### Equity in asset risk and the riskless rate -/

/-- Table II: equity rises with asset risk. -/
theorem Eopt_increasing_in_risk {s2' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hss : s2 < s2')
    (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Eopt r s2 α τ V < Eopt r s2' α τ V := by
  have hs' : 0 < s2' := hs.trans hss
  rw [Eopt_eq hr hs hα hτ0 hτ1 hV, Eopt_eq hr hs' hα hτ0 hτ1 hV]
  have : Gform (bb α τ) (expo r s2') < Gform (bb α τ) (expo r s2) :=
    Gform_strictMonoOn (one_le_bb hα hτ0 hτ1) (expo_pos hr hs') (expo_pos hr hs)
      (expo_strictAnti_s2 hr hs hss)
  exact mul_lt_mul_of_pos_left (by linarith) hV

/-- Table II: equity falls as the riskless rate rises. -/
theorem Eopt_decreasing_in_rate {r' : ℝ} (hr : 0 < r) (hrr : r < r') (hs : 0 < s2)
    (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Eopt r' s2 α τ V < Eopt r s2 α τ V := by
  have hr' : 0 < r' := hr.trans hrr
  rw [Eopt_eq hr hs hα hτ0 hτ1 hV, Eopt_eq hr' hs hα hτ0 hτ1 hV]
  have : Gform (bb α τ) (expo r s2) < Gform (bb α τ) (expo r' s2) :=
    Gform_strictMonoOn (one_le_bb hα hτ0 hτ1) (expo_pos hr hs) (expo_pos hr' hs)
      (expo_strictMono_r hs hrr)
  exact mul_lt_mul_of_pos_left (by linarith) hV

/-! ### The coupon and the riskless rate -/

/-- Table II: the optimal coupon rises with the riskless rate. -/
theorem Copt_increasing_in_rate {r' : ℝ} (hr : 0 < r) (hrr : r < r') (hs : 0 < s2)
    (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Copt r s2 α τ V < Copt r' s2 α τ V := by
  have hr' : 0 < r' := hr.trans hrr
  have hb := bb_pos hα hτ0 hτ1
  have h1t : 0 < 1 - τ := by linarith
  have hφ := phi_strictMono hb (expo_pos hr hs) (expo_strictMono_r hs hrr)
  have hφ0 := phi_pos hb (expo_pos hr hs)
  rw [Copt_eq hr hs hα hτ0 hτ1 V, Copt_eq hr' hs hα hτ0 hτ1 V]
  apply div_lt_div_of_pos_right _ h1t
  have h1 : V * phi (bb α τ) (expo r s2) < V * phi (bb α τ) (expo r' s2) :=
    mul_lt_mul_of_pos_left hφ hV
  have h2 : 0 < V * phi (bb α τ) (expo r s2) := mul_pos hV hφ0
  have h3 : 0 < r + s2 / 2 := by positivity
  nlinarith

/-! ### The yield and the spread in asset risk and the riskless rate -/

/-- Table II: the yield spread rises with asset risk. -/
theorem spreadOpt_increasing_in_risk {s2' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hss : s2 < s2')
    (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    spreadOpt r s2 α τ V < spreadOpt r s2' α τ V := by
  have hs' : 0 < s2' := hs.trans hss
  have hb := bb_pos hα hτ0 hτ1
  have h1t : 0 < 1 - τ := by linarith
  rw [spreadOpt_eq_s hr hs hα hτ0 hτ1 hV, spreadOpt_eq_s hr hs' hα hτ0 hτ1 hV]
  generalize bb α τ = b at *
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e : s2' / 2 * (s2' / 2 + τ * b * r) * ((1 + (1 - τ) * b) * (s2 / 2) + b * r)
      - s2 / 2 * (s2 / 2 + τ * b * r) * ((1 + (1 - τ) * b) * (s2' / 2) + b * r)
      = (s2' - s2) / 2 * ((1 + (1 - τ) * b) * (s2 / 2) * (s2' / 2) + b * r * (s2 / 2 + s2' / 2)
          + τ * b * r * (b * r)) := by ring
  have : 0 < (s2' - s2) / 2 * ((1 + (1 - τ) * b) * (s2 / 2) * (s2' / 2)
      + b * r * (s2 / 2 + s2' / 2) + τ * b * r * (b * r)) := by
    have : 0 < s2' - s2 := by linarith
    positivity
  linarith

/-- Table II: the yield rises with asset risk. -/
theorem yieldOpt_increasing_in_risk {s2' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hss : s2 < s2')
    (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    yieldOpt r s2 α τ V < yieldOpt r s2' α τ V := by
  have := spreadOpt_increasing_in_risk hr hs hss hα hτ0 hτ1 hV
  rw [spreadOpt_eq_yield, spreadOpt_eq_yield] at this
  linarith

/-- Table II: the yield rises with the riskless rate. The spread falls, but by less than the
riskless rate rises. -/
theorem yieldOpt_increasing_in_rate {r' : ℝ} (hr : 0 < r) (hrr : r < r') (hs : 0 < s2)
    (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    yieldOpt r s2 α τ V < yieldOpt r' s2 α τ V := by
  have hr' : 0 < r' := hr.trans hrr
  have hb := bb_pos hα hτ0 hτ1
  have h1t : 0 < 1 - τ := by linarith
  have h1 := spreadOpt_eq_s hr hs hα hτ0 hτ1 hV
  have h2 := spreadOpt_eq_s hr' hs hα hτ0 hτ1 hV
  rw [spreadOpt_eq_yield] at h1 h2
  have e1 : yieldOpt r s2 α τ V = r + s2 / 2 * (s2 / 2 + τ * bb α τ * r)
      / ((1 + (1 - τ) * bb α τ) * (s2 / 2) + bb α τ * r) := by linarith
  have e2 : yieldOpt r' s2 α τ V = r' + s2 / 2 * (s2 / 2 + τ * bb α τ * r')
      / ((1 + (1 - τ) * bb α τ) * (s2 / 2) + bb α τ * r') := by linarith
  rw [e1, e2]
  generalize bb α τ = b at *
  obtain ⟨s, hs2⟩ : ∃ s, s = s2 / 2 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs2]; positivity
  rw [← hs2]
  have hD : 0 < (1 + (1 - τ) * b) * s + b * r := by positivity
  have hD' : 0 < (1 + (1 - τ) * b) * s + b * r' := by positivity
  rw [← sub_pos]
  have e : r' + s * (s + τ * b * r') / ((1 + (1 - τ) * b) * s + b * r')
      - (r + s * (s + τ * b * r) / ((1 + (1 - τ) * b) * s + b * r))
      = (r' - r) * (s ^ 2 * (1 + b * (1 - τ) + (1 - τ) * b ^ 2)
          + (1 + (1 - τ) * b) * s * b * (r + r') + b ^ 2 * r * r')
        / (((1 + (1 - τ) * b) * s + b * r') * ((1 + (1 - τ) * b) * s + b * r)) := by
    field_simp
    ring
  rw [e]
  have : 0 < r' - r := by linarith
  positivity

end

end Leland
