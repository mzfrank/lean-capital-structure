import Mathlib

/-!
# Examples for Section 7 of the teaching note "Lean and AI in Finance Research"

Each section is one example from the note.
-/

namespace TeachAI

/-! ## 1. Put call parity -/

section Parity

variable {S : Type}

/-- Price of a payoff with state prices `q`. -/
def price [Fintype S] (q Y : S → ℝ) : ℝ := ∑ s, q s * Y s

/-- A call on the stock with strike `K`. -/
def call (P : S → ℝ) (K : ℝ) : S → ℝ := fun s => max (P s - K) 0

/-- A put on the stock with strike `K`. -/
def put (P : S → ℝ) (K : ℝ) : S → ℝ := fun s => max (K - P s) 0

/-- In every state, a call minus a put pays the stock minus the strike. -/
theorem payoff_parity (P : S → ℝ) (K : ℝ) (s : S) :
    call P K s - put P K s = P s - K := by
  unfold call put
  rcases le_total (P s) K with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- Put call parity. The hypothesis `hr` says that a riskless bond paying one
in every state is worth `1 / (1 + r)`. -/
theorem put_call_parity [Fintype S] (q P : S → ℝ) (K r : ℝ)
    (hr : ∑ s, q s = 1 / (1 + r)) :
    price q (call P K) - price q (put P K) = price q P - K / (1 + r) := by
  unfold price
  rw [← Finset.sum_sub_distrib]
  have h : ∀ s ∈ (Finset.univ : Finset S),
      q s * call P K s - q s * put P K s = q s * P s - q s * K := by
    intro s _
    rw [← mul_sub, payoff_parity]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.sum_mul, hr]
  ring

end Parity

/-! ## 2. Risk shifting -/

section RiskShift

/-- Equity value when the asset value is `a + h` in one state and `a - h` in
the other, each state has a state price of one half, and debt has face
value `D`. -/
noncomputable def equityValue (a D h : ℝ) : ℝ :=
  (max (a + h - D) 0 + max (a - h - D) 0) / 2

/-- Debt value in the same setting. -/
noncomputable def debtValue (a D h : ℝ) : ℝ :=
  (min (a + h) D + min (a - h) D) / 2

/-- A wider spread of asset values never lowers the value of equity. -/
theorem equity_gains_from_risk (a D h₁ h₂ : ℝ) (h0 : 0 ≤ h₁) (h12 : h₁ ≤ h₂) :
    equityValue a D h₁ ≤ equityValue a D h₂ := by
  unfold equityValue
  simp only [max_def]
  split_ifs <;> linarith

/-- The gain to equity is exactly the loss to debt. -/
theorem debt_plus_equity (a D h : ℝ) :
    debtValue a D h + equityValue a D h = a := by
  unfold debtValue equityValue
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- So a wider spread never raises the value of debt. -/
theorem debt_loses_from_risk (a D h₁ h₂ : ℝ) (h0 : 0 ≤ h₁) (h12 : h₁ ≤ h₂) :
    debtValue a D h₂ ≤ debtValue a D h₁ := by
  have e1 := debt_plus_equity a D h₁
  have e2 := debt_plus_equity a D h₂
  have := equity_gains_from_risk a D h₁ h₂ h0 h12
  linarith

/-- A numerical case: assets of 100, debt of 90. Raising the spread from 0 to 20
shifts 5 of value from debt to equity. -/
example : equityValue 100 90 0 = 10 ∧ equityValue 100 90 20 = 15 := by
  unfold equityValue; norm_num

/-- The deletion test. Without `0 ≤ h₁`, the claim fails: a spread of -30 is
really a spread of 30, which is wider than a spread of 0. -/
example : ¬ (equityValue 100 90 (-30) ≤ equityValue 100 90 0) := by
  unfold equityValue; norm_num

end RiskShift

/-! ## 3. Net present value and the internal rate of return -/

section IRR

/-- A conventional project: pay `I` today, receive `C` in one period. -/
noncomputable def npv2 (I C r : ℝ) : ℝ := -I + C / (1 + r)

/-- For a conventional project, the net present value is positive exactly when
the discount rate is below the internal rate of return `C / I - 1`. -/
theorem npv_pos_iff (I C r : ℝ) (hI : 0 < I) (hr : -1 < r) :
    0 < npv2 I C r ↔ r < C / I - 1 := by
  unfold npv2
  have h1 : 0 < 1 + r := by linarith
  rw [lt_sub_iff_add_lt, lt_div_iff₀ hI]
  constructor
  · intro h
    have h2 : I < C / (1 + r) := by linarith
    rw [lt_div_iff₀ h1] at h2
    linarith
  · intro h
    have h2 : I < C / (1 + r) := by
      rw [lt_div_iff₀ h1]
      linarith
    linarith

/-- A project with cash flows -1, 5, -6. -/
noncomputable def npv3 (r : ℝ) : ℝ := -1 + 5 / (1 + r) - 6 / (1 + r) ^ 2

/-- It has two internal rates of return, 100 percent and 200 percent. -/
example : npv3 1 = 0 ∧ npv3 2 = 0 := by unfold npv3; norm_num

/-- Its net present value is negative at a zero discount rate and positive at
150 percent. "Accept if the discount rate is below the IRR" has no meaning. -/
example : npv3 0 < 0 ∧ 0 < npv3 (3 / 2) ∧ npv3 3 < 0 := by
  unfold npv3; norm_num

/-- Without `0 < I` the rule reverses. Receive 1 today and repay 2 next
period: the net present value is positive at `r = 2`, although `r` exceeds
`C / I - 1 = 1`. -/
example : 0 < npv2 (-1) (-2) 2 ∧ ¬ ((2 : ℝ) < (-2) / (-1) - 1) := by
  unfold npv2; norm_num

end IRR

/-! ## 4. The Gordon growth formula -/

section Gordon

/-- The value of a dividend `D` growing at rate `g`, discounted at rate `r`,
is `D / (r - g)` when `-1 < g < r`. -/
theorem gordon (D r g : ℝ) (hg : -1 < g) (hgr : g < r) :
    ∑' t : ℕ, D * (1 + g) ^ t / (1 + r) ^ (t + 1) = D / (r - g) := by
  have hr : 0 < 1 + r := by linarith
  have hx0 : 0 ≤ (1 + g) / (1 + r) := div_nonneg (by linarith) hr.le
  have hx1 : (1 + g) / (1 + r) < 1 := (div_lt_one hr).mpr (by linarith)
  have hterm : ∀ t : ℕ, D * (1 + g) ^ t / (1 + r) ^ (t + 1)
      = D / (1 + r) * ((1 + g) / (1 + r)) ^ t := by
    intro t
    rw [div_pow, pow_succ]
    field_simp
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hx0 hx1]
  have hrg : r - g ≠ 0 := by
    have : 0 < r - g := by linarith
    exact this.ne'
  have hsub : 1 - (1 + g) / (1 + r) = (r - g) / (1 + r) := by
    field_simp
    ring
  rw [hsub, inv_div]
  field_simp

/-- If the dividend grows at the discount rate, the sum diverges. Lean then
defines the infinite sum to be zero. A valuation written without the
hypothesis `g < r` silently values this stock at zero. -/
theorem gordon_junk (D r : ℝ) (hD : D ≠ 0) (hr : -1 < r) :
    ∑' t : ℕ, D * (1 + r) ^ t / (1 + r) ^ (t + 1) = 0 := by
  have h1 : (1 + r) ≠ 0 := by
    have : 0 < 1 + r := by linarith
    exact this.ne'
  have hterm : ∀ t : ℕ, D * (1 + r) ^ t / (1 + r) ^ (t + 1) = D / (1 + r) := by
    intro t
    rw [pow_succ]
    field_simp
  simp_rw [hterm]
  apply tsum_eq_zero_of_not_summable
  rw [summable_const_iff]
  exact div_ne_zero hD h1

/-- A statement with `HasSum` says two things at once: the series converges,
and its sum is `D / (r - g)`. It cannot hold by convention. -/
theorem gordon_hasSum (D r g : ℝ) (hg : -1 < g) (hgr : g < r) :
    HasSum (fun t : ℕ => D * (1 + g) ^ t / (1 + r) ^ (t + 1)) (D / (r - g)) := by
  have hr : 0 < 1 + r := by linarith
  have hx0 : 0 ≤ (1 + g) / (1 + r) := div_nonneg (by linarith) hr.le
  have hx1 : (1 + g) / (1 + r) < 1 := (div_lt_one hr).mpr (by linarith)
  have hgeo := (hasSum_geometric_of_lt_one hx0 hx1).mul_left (D / (1 + r))
  have hterm : (fun t : ℕ => D * (1 + g) ^ t / (1 + r) ^ (t + 1))
      = fun t : ℕ => D / (1 + r) * ((1 + g) / (1 + r)) ^ t := by
    funext t
    rw [div_pow, pow_succ]
    field_simp
  have hrg : r - g ≠ 0 := by
    have : 0 < r - g := by linarith
    exact this.ne'
  have hsub : 1 - (1 + g) / (1 + r) = (r - g) / (1 + r) := by
    field_simp
    ring
  have hval : D / (1 + r) * (1 - (1 + g) / (1 + r))⁻¹ = D / (r - g) := by
    rw [hsub, inv_div]
    field_simp
  rw [hterm, ← hval]
  exact hgeo

/-- When the dividend grows at the discount rate, the value of the first `n`
dividends is `n` times `D / (1 + r)`. It grows without bound as `n` grows. -/
theorem gordon_partial (D r : ℝ) (hr : -1 < r) (n : ℕ) :
    ∑ t ∈ Finset.range n, D * (1 + r) ^ t / (1 + r) ^ (t + 1)
      = n * (D / (1 + r)) := by
  have h1 : (1 + r) ≠ 0 := by
    have : 0 < 1 + r := by linarith
    exact this.ne'
  have hterm : ∀ t ∈ Finset.range n,
      D * (1 + r) ^ t / (1 + r) ^ (t + 1) = D / (1 + r) := by
    intro t _
    rw [pow_succ]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end Gordon

/-! ## 5. Instrumental variables and the local average treatment effect -/

section LATE

/-- A population with three types. `pa`, `pn`, `pc` are the shares of always
takers, never takers and compliers. `ya` is the mean outcome of always takers,
who are always treated. `yn` is the mean outcome of never takers, who are never
treated. `y1` and `y0` are the mean treated and untreated outcomes of
compliers. -/
structure Population where
  pa : ℝ
  pn : ℝ
  pc : ℝ
  ya : ℝ
  yn : ℝ
  y1 : ℝ
  y0 : ℝ

variable (m : Population)

/-- Mean outcome among units with instrument `Z = 1`. -/
def meanY1 : ℝ := m.pa * m.ya + m.pn * m.yn + m.pc * m.y1
/-- Mean outcome among units with instrument `Z = 0`. -/
def meanY0 : ℝ := m.pa * m.ya + m.pn * m.yn + m.pc * m.y0
/-- Share treated among units with `Z = 1`. -/
def meanD1 : ℝ := m.pa + m.pc
/-- Share treated among units with `Z = 0`. -/
def meanD0 : ℝ := m.pa

/-- The Wald ratio equals the average effect for compliers. -/
theorem wald_eq_late (hc : m.pc ≠ 0) :
    (meanY1 m - meanY0 m) / (meanD1 m - meanD0 m) = m.y1 - m.y0 := by
  unfold meanY1 meanY0 meanD1 meanD0
  have : m.pa + m.pc - m.pa = m.pc := by ring
  rw [this]
  field_simp
  ring

/-- With defiers (share `pd`, mean outcomes `z1`, `z0`), the Wald ratio is a
difference of the two groups' effects, scaled by `pc - pd`. -/
theorem wald_with_defiers (pa pn pc pd ya yn y1 y0 z1 z0 : ℝ) :
    ((pa * ya + pn * yn + pc * y1 + pd * z0)
      - (pa * ya + pn * yn + pc * y0 + pd * z1))
      / ((pa + pc) - (pa + pd))
    = (pc * (y1 - y0) - pd * (z1 - z0)) / (pc - pd) := by
  congr 1 <;> ring

/-- Compliers gain 1 and defiers gain 4 from treatment, yet the Wald ratio
is negative. -/
example : (0.3 * (1 : ℝ) - 0.2 * 4) / (0.3 - 0.2) = -5 := by norm_num

end LATE

/-! ## 6. Solutions to two exercises -/

section Exercises

/-- Equity value with existing assets paying `a₁` in one state and `a₂` in the
other, a new project paying `x` in both states, and debt `D`. Each state has
a state price of one half. -/
noncomputable def equityWith (a₁ a₂ x D : ℝ) : ℝ :=
  (max (a₁ + x - D) 0 + max (a₂ + x - D) 0) / 2

/-- Debt overhang. The project costs 10 and pays 15, so its net present value
is 5. Equity, which pays the 10, gains only 7.5 and rejects it. -/
example : equityWith 20 100 15 80 - equityWith 20 100 0 80 = 15 / 2 ∧
    equityWith 20 100 15 80 - equityWith 20 100 0 80 < 10 := by
  unfold equityWith; norm_num

/-- Difference in differences. `yT0`, `yT1` are treated group means before and
after, `yC0`, `yC1` control group means, and `yT1u` the mean the treated group
would have had after without treatment. Parallel trends gives the result. -/
theorem did_eq_att (yT0 yT1 yC0 yC1 yT1u : ℝ)
    (parallel : yT1u - yT0 = yC1 - yC0) :
    (yT1 - yT0) - (yC1 - yC0) = yT1 - yT1u := by
  linarith

end Exercises

/-! ## 7. A tax shield capped by profit (the optional exercise of Appendix E) -/

section Capped

/-- Firm value net of unlevered value when interest `r * D` can be deducted
only against profit `π`. -/
noncomputable def valueCap (τ r π : ℝ) (c : ℝ → ℝ) (D : ℝ) : ℝ :=
  τ * min (r * D) π - c D

/-- `D` is an optimal debt level on the range from zero to `Dbar`. -/
def IsOpt (V : ℝ → ℝ) (Dbar D : ℝ) : Prop :=
  0 ≤ D ∧ D ≤ Dbar ∧ ∀ D', 0 ≤ D' → D' ≤ Dbar → V D' ≤ V D

/-- A counterexample. There is no distress cost, the tax rate and the interest
rate are one, and debt is chosen between 0 and 3. Debt of 3 is optimal when
profit is 1, and debt of 2 is optimal when profit is 2. So an optimum at low
profit can exceed an optimum at high profit. -/
example : IsOpt (valueCap 1 1 1 (fun _ => 0)) 3 3 ∧
    IsOpt (valueCap 1 1 2 (fun _ => 0)) 3 2 := by
  unfold IsOpt valueCap
  refine ⟨⟨by norm_num, le_rfl, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩⟩
  · intro D' _ _
    norm_num
  · intro D' _ _
    norm_num

/-- Exercise 4. The distress cost `2 * τ ^ 2 * D` depends on the tax rate.
Debt is chosen between 0 and 1. At a tax rate of one quarter the optimum is
debt of 1. At a tax rate of three quarters the optimum is debt of 0. So a
higher tax rate can lower optimal debt. -/
example : IsOpt (fun D : ℝ => 1 / 4 * D - 2 * (1 / 4) ^ 2 * D) 1 1 ∧
    IsOpt (fun D : ℝ => 3 / 4 * D - 2 * (3 / 4) ^ 2 * D) 1 0 := by
  unfold IsOpt
  refine ⟨⟨by norm_num, le_rfl, ?_⟩, ⟨le_rfl, by norm_num, ?_⟩⟩
  · intro D' _ h1
    norm_num
    linarith
  · intro D' h0 _
    norm_num
    linarith

/-- What is true. If the optimum at the higher profit level is unique, every
optimum at the lower profit level is at most that optimum. -/
theorem capped_monotone (τ r Dbar π₁ π₂ : ℝ) (c : ℝ → ℝ)
    (hτ : 0 ≤ τ) (hr : 0 ≤ r) (hπ : π₁ ≤ π₂) (D₁ D₂ : ℝ)
    (h₁ : IsOpt (valueCap τ r π₁ c) Dbar D₁)
    (h₂ : IsOpt (valueCap τ r π₂ c) Dbar D₂)
    (huniq : ∀ D, IsOpt (valueCap τ r π₂ c) Dbar D → D = D₂) :
    D₁ ≤ D₂ := by
  by_contra hnot
  have hlt : D₂ < D₁ := not_le.mp hnot
  obtain ⟨a0, a1, amax⟩ := h₁
  obtain ⟨b0, b1, bmax⟩ := h₂
  have huv : r * D₂ ≤ r * D₁ := mul_le_mul_of_nonneg_left hlt.le hr
  have key : min (r * D₁) π₁ - min (r * D₂) π₁
      ≤ min (r * D₁) π₂ - min (r * D₂) π₂ := by
    simp only [min_def]
    split_ifs <;> linarith
  have e := mul_le_mul_of_nonneg_left key hτ
  rw [mul_sub, mul_sub] at e
  have ha := amax D₂ b0 b1
  unfold valueCap at ha
  have hD1 : IsOpt (valueCap τ r π₂ c) Dbar D₁ := by
    refine ⟨a0, a1, ?_⟩
    intro D' h0 h1
    have hb := bmax D' h0 h1
    unfold valueCap at hb ⊢
    linarith
  have := huniq D₁ hD1
  linarith

end Capped

end TeachAI

#print axioms TeachAI.put_call_parity
#print axioms TeachAI.equity_gains_from_risk
#print axioms TeachAI.debt_loses_from_risk
#print axioms TeachAI.npv_pos_iff
#print axioms TeachAI.gordon
#print axioms TeachAI.gordon_junk
#print axioms TeachAI.wald_eq_late
#print axioms TeachAI.wald_with_defiers
#print axioms TeachAI.did_eq_att
#print axioms TeachAI.gordon_hasSum
#print axioms TeachAI.gordon_partial
#print axioms TeachAI.capped_monotone
