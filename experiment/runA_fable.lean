import Mathlib

/-!
# Modigliani and Miller with corporate taxes: a one period model

There is one date at which uncertainty resolves. The state space `Ω` is finite.
Claims are priced by a linear rule with state prices `q`, which is what absence
of arbitrage delivers in a frictionless market.

A firm has pre-tax operating cash flow `X ω`. It pays `B ω` in total to its
debtholders, of which `interest ω` is deductible from taxable income. The
corporate tax rate is `τ`. Not compiled here: written without access to Lean.

Main results:
* `mm_tax` : V_L = V_U + τ * PV(deductible interest).
* `mm_tax_riskless` : with riskless debt of principal `D` at rate `r`,
  E + D = V_U + τ * r * D / (1 + r).
* `mm_tax_fully_deductible` : if the whole debt payment is deductible,
  V_L = V_U + τ * (value of debt).
* `mm_no_tax` : with τ = 0 firm value does not depend on debt.
-/

open Finset BigOperators

namespace MMTax

variable {Ω : Type*} [Fintype Ω]

/-- Price today of a state contingent payoff `Y` under state prices `q`. -/
def price (q : Ω → ℝ) (Y : Ω → ℝ) : ℝ := ∑ ω, q ω * Y ω

/-- A constant payoff is priced at the sum of state prices times the constant. -/
lemma price_const (q : Ω → ℝ) (c : ℝ) :
    price q (fun _ => c) = (∑ ω, q ω) * c := by
  unfold price
  rw [Finset.sum_mul]

/-- A firm: operating cash flow, total payment to debt, deductible interest. -/
structure Firm (Ω : Type*) where
  /-- pre-tax operating cash flow -/
  X : Ω → ℝ
  /-- total payment to debtholders (principal plus interest) -/
  B : Ω → ℝ
  /-- the part of the debt payment that is tax deductible -/
  interest : Ω → ℝ

/-- Corporate tax bill in state `ω`. -/
def tax (τ : ℝ) (F : Firm Ω) (ω : Ω) : ℝ := τ * (F.X ω - F.interest ω)

/-- Payoff to equity in state `ω`. -/
def equity (τ : ℝ) (F : Firm Ω) (ω : Ω) : ℝ := F.X ω - tax τ F ω - F.B ω

/-- After-tax payoff of the same assets financed only with equity. -/
def unlevered (τ : ℝ) (F : Firm Ω) (ω : Ω) : ℝ := (1 - τ) * F.X ω

/-- State by state, investors in the levered firm receive the unlevered payoff
plus the tax saved on interest. -/
theorem payoff_identity (τ : ℝ) (F : Firm Ω) (ω : Ω) :
    equity τ F ω + F.B ω = unlevered τ F ω + τ * F.interest ω := by
  simp only [equity, tax, unlevered]
  ring

/-- **Modigliani and Miller with corporate taxes.**
Levered firm value equals unlevered value plus the value of the tax shield. -/
theorem mm_tax (q : Ω → ℝ) (τ : ℝ) (F : Firm Ω) :
    price q (equity τ F) + price q F.B
      = price q (unlevered τ F) + τ * price q F.interest := by
  unfold price
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω _
  simp only [equity, tax, unlevered]
  ring

/-- If the whole payment to debt is deductible, the tax shield is `τ` times
the market value of debt. -/
theorem mm_tax_fully_deductible (q : Ω → ℝ) (τ : ℝ) (F : Firm Ω)
    (h : F.interest = F.B) :
    price q (equity τ F) + price q F.B
      = price q (unlevered τ F) + τ * price q F.B := by
  have h' := mm_tax q τ F
  rw [h] at h'
  exact h'

lemma unlevered_zero (F : Firm Ω) : unlevered 0 F = F.X := by
  funext ω
  simp [unlevered]

/-- With no corporate tax, firm value is the value of the operating cash flow,
whatever the debt policy. This is the original irrelevance proposition. -/
theorem mm_no_tax (q : Ω → ℝ) (F : Firm Ω) :
    price q (equity 0 F) + price q F.B = price q F.X := by
  have h := mm_tax q 0 F
  rw [zero_mul, add_zero] at h
  rw [h, unlevered_zero]

/-! ### Riskless debt -/

/-- A firm with riskless debt: principal `D`, interest rate `r`. It repays
`(1 + r) * D` in every state and deducts the interest `r * D`. -/
def risklessFirm (X : Ω → ℝ) (D r : ℝ) : Firm Ω where
  X := X
  B := fun _ => (1 + r) * D
  interest := fun _ => r * D

/-- Riskless debt sells at par when state prices sum to `1 / (1 + r)`. -/
theorem riskless_debt_value (q : Ω → ℝ) (X : Ω → ℝ) (D r : ℝ)
    (hr : 1 + r ≠ 0) (hq : ∑ ω, q ω = 1 / (1 + r)) :
    price q (risklessFirm X D r).B = D := by
  show price q (fun _ => (1 + r) * D) = D
  rw [price_const, hq, one_div, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

/-- Present value of the interest payment on riskless debt. -/
theorem riskless_interest_value (q : Ω → ℝ) (X : Ω → ℝ) (D r : ℝ)
    (hq : ∑ ω, q ω = 1 / (1 + r)) :
    price q (risklessFirm X D r).interest = r * D / (1 + r) := by
  show price q (fun _ => r * D) = r * D / (1 + r)
  rw [price_const, hq]
  ring

/-- **MM with taxes and riskless debt.**
Equity plus debt equals unlevered value plus `τ r D / (1 + r)`. -/
theorem mm_tax_riskless (q : Ω → ℝ) (τ : ℝ) (X : Ω → ℝ) (D r : ℝ)
    (hr : 1 + r ≠ 0) (hq : ∑ ω, q ω = 1 / (1 + r)) :
    price q (equity τ (risklessFirm X D r)) + D
      = price q (unlevered τ (risklessFirm X D r)) + τ * (r * D / (1 + r)) := by
  have h := mm_tax q τ (risklessFirm X D r)
  rw [riskless_debt_value q X D r hr hq, riskless_interest_value q X D r hq] at h
  exact h

/-- The tax shield is strictly positive when the tax rate, the interest rate
and the amount of debt are all positive. -/
theorem tax_shield_pos (τ D r : ℝ) (hτ : 0 < τ) (hr : 0 < r) (hD : 0 < D) :
    0 < τ * (r * D / (1 + r)) :=
  mul_pos hτ (div_pos (mul_pos hr hD) (by linarith))

/-- With positive tax and interest rates, the levered firm is worth strictly
more than the unlevered firm. -/
theorem levered_gt_unlevered (q : Ω → ℝ) (τ : ℝ) (X : Ω → ℝ) (D r : ℝ)
    (hτ : 0 < τ) (hr : 0 < r) (hD : 0 < D)
    (hq : ∑ ω, q ω = 1 / (1 + r)) :
    price q (unlevered τ (risklessFirm X D r))
      < price q (equity τ (risklessFirm X D r)) + D := by
  have hne : 1 + r ≠ 0 := by linarith
  rw [mm_tax_riskless q τ X D r hne hq]
  have hpos := tax_shield_pos τ D r hτ hr hD
  linarith

end MMTax
