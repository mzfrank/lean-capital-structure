import Mathlib

/-!
# Modigliani-Miller with corporate taxes: a one-period model

Dates are `0` and `1`. The firm earns operating income `X` at date `1`, known with
certainty. Corporate tax is levied at rate `τ` on taxable income. At date `0` the firm
borrows `D` at the riskless rate `r`, and at date `1` it repays `(1 + r) * D`. Interest
is deductible, so taxable income is `X - r * D`. Every claim is discounted at `r`, so a
riskless claim is worth its present value at `r`.

Result: the levered firm value exceeds the unlevered firm value by the present value of
the interest tax shield, `τ * r * D / (1 + r)`. With perpetual debt rolled over at the
same rate, the per-period shield `τ * r * D` has present value `τ * D`. The one-period
model gives the discounted shield.
-/

namespace MMTax

/-- Corporate tax at date `1` when the firm has debt `D` at rate `r`. -/
def tax (τ X r D : ℝ) : ℝ := τ * (X - r * D)

/-- Cash flow available to all capital providers at date `1`, after tax and before debt service. -/
def operatingCashFlowAfterTax (τ X r D : ℝ) : ℝ := X - tax τ X r D

/-- Date-`0` value of the unlevered firm (no debt, so tax is `τ * X`). -/
def unleveredValue (τ X r : ℝ) : ℝ := (X - τ * X) / (1 + r)

/-- Date-`0` value of the riskless debt: the promised payment `(1 + r) * D` discounted at `r`. -/
def debtValue (r D : ℝ) : ℝ := ((1 + r) * D) / (1 + r)

/-- Date-`0` value of equity: the date-`1` residual cash flow discounted at `r`. -/
def equityValue (τ X r D : ℝ) : ℝ :=
  (operatingCashFlowAfterTax τ X r D - (1 + r) * D) / (1 + r)

/-- Date-`0` value of the levered firm as the sum of its claims. -/
def leveredValue (τ X r D : ℝ) : ℝ := equityValue τ X r D + debtValue r D

/-- Additivity: the levered firm value is the present value of its total after-tax cash flow. -/
theorem leveredValue_eq_pv (τ X r D : ℝ) :
    leveredValue τ X r D = operatingCashFlowAfterTax τ X r D / (1 + r) := by
  simp only [leveredValue, equityValue, debtValue]
  rw [div_add_div_same, sub_add_cancel]

/-- Modigliani-Miller with corporate taxes: the value gain from leverage is the
present value of the interest tax shield, `τ * r * D / (1 + r)`. -/
theorem mm_tax (τ X r D : ℝ) :
    leveredValue τ X r D - unleveredValue τ X r = τ * r * D / (1 + r) := by
  rw [leveredValue_eq_pv]
  simp only [operatingCashFlowAfterTax, tax, unleveredValue]
  ring

/-- With nonnegative tax rate, interest rate and debt, leverage weakly raises firm value. -/
theorem unlevered_le_levered {τ X r D : ℝ} (hτ : 0 ≤ τ) (hr : 0 ≤ r) (hD : 0 ≤ D) :
    unleveredValue τ X r ≤ leveredValue τ X r D := by
  have h := mm_tax τ X r D
  have hr1 : 0 ≤ 1 + r := by linarith
  have hshield : 0 ≤ τ * r * D / (1 + r) :=
    div_nonneg (mul_nonneg (mul_nonneg hτ hr) hD) hr1
  linarith

/-- Without corporate tax (`τ = 0`), leverage is irrelevant: the levered and unlevered
values coincide. -/
theorem mm_no_tax (X r D : ℝ) : leveredValue 0 X r D = unleveredValue 0 X r := by
  have h := mm_tax 0 X r D
  have h0 : (0 : ℝ) * r * D / (1 + r) = 0 := by simp
  exact sub_eq_zero.mp (h.trans h0)

/-- When the riskless rate satisfies `1 + r ≠ 0`, the date-`0` value of riskless debt equals
its principal `D`. -/
theorem debtValue_eq_face {r D : ℝ} (hr : 1 + r ≠ 0) : debtValue r D = D := by
  unfold debtValue
  field_simp

end MMTax
