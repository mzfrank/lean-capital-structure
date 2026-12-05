import Mathlib

/-!
# Exercise. Modigliani and Miller with corporate taxes

This file was constructed for this exercise, in the manner of a file an AI model
might produce when asked to "formalize Modigliani-Miller with corporate taxes in a
one period model". It compiles.

Write half a page answering these questions.

1. State in ordinary language exactly what `mm_with_taxes` says.
2. List every assumption built into the definitions and hypotheses.
3. Compare with the textbook statement that the value of the levered firm
   equals the value of the unlevered firm plus the tax rate times debt.
   What matches? What is different? What is missing?
4. Is there any economically unreasonable case that the theorem covers?

Notation. `X s` is pre-tax cash flow in state `s`. `B` is the amount
borrowed. `r` is the interest rate on the debt. `τ` is the corporate tax
rate. `q s` is the state price of state `s`.
-/

namespace MMTaxes

variable {S : Type} [Fintype S]

/-- The price today of a payoff `Y`, given state prices `q`. -/
def price (q Y : S → ℝ) : ℝ := ∑ s, q s * Y s

/-- Value of the firm with no debt: all cash flow is taxed. -/
def unleveredValue (q X : S → ℝ) (τ : ℝ) : ℝ :=
  price q (fun s => (1 - τ) * X s)

/-- Value of the firm with debt: interest `r * B` is deducted before tax. -/
def leveredValue (q X : S → ℝ) (τ r B : ℝ) : ℝ :=
  price q (fun s => X s - τ * (X s - r * B))

theorem mm_with_taxes (q X : S → ℝ) (τ r B : ℝ)
    (hrf : ∑ s, q s = 1 / (1 + r)) :
    leveredValue q X τ r B = unleveredValue q X τ + τ * r * B / (1 + r) := by
  unfold leveredValue unleveredValue price
  have h : ∀ s, q s * (X s - τ * (X s - r * B))
      = q s * ((1 - τ) * X s) + τ * r * B * q s := by
    intro s; ring
  simp only [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hrf]
  ring

end MMTaxes
