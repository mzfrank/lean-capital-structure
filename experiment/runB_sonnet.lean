import Mathlib

/-!
Modigliani and Miller with corporate taxes in a one period model.

Setting. There is a finite set of states Ω at date 1. A pricing vector q gives the
date 0 price of one unit of payoff in each state, so a payoff Y is worth
value q Y = ∑ ω, q ω * Y ω. Valuation is linear, which is what rules out arbitrage
between claims on the same cash flows.

The firm has pre tax operating income X ω. The corporate tax rate is τ. Debt
promises a payment B in every state, and its price today is its value under q.
Interest is the promised payment minus the amount borrowed, and it is deductible.
Equity receives what remains after taxes and after debt is repaid.
The statement proved is: value of levered firm = value of unlevered firm plus the
value of the interest tax shield. With τ = 0 this is Proposition I without taxes.
-/

noncomputable section

namespace MMTax

open Finset

variable {Ω : Type*} [Fintype Ω]

/-- Date 0 value of a state contingent payoff under state prices `q`. -/
def value (q : Ω → ℝ) (Y : Ω → ℝ) : ℝ := ∑ ω, q ω * Y ω

/-- After tax payoff of the unlevered firm: operating income less taxes. -/
def unlevPayoff (τ : ℝ) (X : Ω → ℝ) : Ω → ℝ := fun ω => X ω - τ * X ω

/-- Payoff of debt that promises `B` in every state. -/
def debtPayoff (B : ℝ) : Ω → ℝ := fun _ => B

/-- Market value of the debt. -/
def debtValue (q : Ω → ℝ) (B : ℝ) : ℝ := value q (debtPayoff B)

/-- Interest is the promised payment minus the amount borrowed. -/
def interest (q : Ω → ℝ) (B : ℝ) : ℝ := B - debtValue q B

/-- Equity payoff: income, less tax on income net of interest, less the debt payment. -/
def equityPayoff (τ : ℝ) (X : Ω → ℝ) (I B : ℝ) : Ω → ℝ :=
  fun ω => X ω - τ * (X ω - I) - B

/-- Market value of the levered firm: equity plus debt. -/
def levValue (q : Ω → ℝ) (τ : ℝ) (X : Ω → ℝ) (B : ℝ) : ℝ :=
  value q (equityPayoff τ X (interest q B) B) + debtValue q B

/-- Market value of the unlevered firm. -/
def unlevValue (q : Ω → ℝ) (τ : ℝ) (X : Ω → ℝ) : ℝ :=
  value q (unlevPayoff τ X)

/-- Value of the interest tax shield: the tax saving τ * I in every state, priced by `q`. -/
def taxShieldValue (q : Ω → ℝ) (τ : ℝ) (B : ℝ) : ℝ :=
  value q (fun _ => τ * interest q B)

/-- The tax shield is worth τ times interest times the sum of state prices. -/
theorem taxShieldValue_eq (q : Ω → ℝ) (τ B : ℝ) :
    taxShieldValue q τ B = τ * interest q B * ∑ ω, q ω := by
  unfold taxShieldValue value
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- The value of riskless debt is the promised payment times the sum of state prices. -/
theorem debtValue_eq (q : Ω → ℝ) (B : ℝ) :
    debtValue q B = B * ∑ ω, q ω := by
  unfold debtValue value debtPayoff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

/-- Logic of the proof. In every state, equity plus debt pays the after tax income of
the unlevered firm plus the tax saving on interest. Values are linear in payoffs,
so the same identity holds for values. This version allows any interest amount `I`. -/
theorem levered_value_general (q : Ω → ℝ) (X : Ω → ℝ) (τ B I : ℝ) :
    value q (equityPayoff τ X I B) + value q (debtPayoff B)
      = value q (unlevPayoff τ X) + τ * I * ∑ ω, q ω := by
  simp only [value, equityPayoff, debtPayoff, unlevPayoff]
  have key : ∀ ω, q ω * (X ω - τ * (X ω - I) - B) + q ω * B
      = q ω * (X ω - τ * X ω) + τ * I * q ω := by
    intro ω
    ring
  rw [← Finset.sum_add_distrib]
  calc ∑ ω, (q ω * (X ω - τ * (X ω - I) - B) + q ω * B)
      = ∑ ω, (q ω * (X ω - τ * X ω) + τ * I * q ω) :=
        Finset.sum_congr rfl (fun ω _ => key ω)
    _ = ∑ ω, q ω * (X ω - τ * X ω) + τ * I * ∑ ω, q ω := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- Modigliani and Miller with corporate taxes: levered value equals unlevered value
plus the value of the interest tax shield. -/
theorem mm_with_taxes (q : Ω → ℝ) (τ : ℝ) (X : Ω → ℝ) (B : ℝ) :
    levValue q τ X B = unlevValue q τ X + taxShieldValue q τ B := by
  rw [taxShieldValue_eq]
  exact levered_value_general q X τ B (interest q B)

/-- The gain from leverage in terms of the amount borrowed `D = debtValue q B`. -/
theorem leverage_gain (q : Ω → ℝ) (τ : ℝ) (X : Ω → ℝ) (B : ℝ) :
    levValue q τ X B - unlevValue q τ X
      = τ * (B - debtValue q B) * ∑ ω, q ω := by
  have h := mm_with_taxes q τ X B
  rw [taxShieldValue_eq] at h
  unfold interest at h
  linarith

/-- Proposition I without taxes: capital structure does not affect firm value. -/
theorem mm_no_taxes (q : Ω → ℝ) (X : Ω → ℝ) (B : ℝ) :
    levValue q 0 X B = unlevValue q 0 X := by
  rw [mm_with_taxes, taxShieldValue_eq]
  simp

/-- With a positive tax rate, positive interest and positive state prices, leverage
strictly raises firm value. -/
theorem leverage_raises_value (q : Ω → ℝ) (τ : ℝ) (X : Ω → ℝ) (B : ℝ)
    (hτ : 0 < τ) (hI : 0 < interest q B) (hq : 0 < ∑ ω, q ω) :
    unlevValue q τ X < levValue q τ X B := by
  have h := mm_with_taxes q τ X B
  rw [taxShieldValue_eq] at h
  have : 0 < τ * interest q B * ∑ ω, q ω := by positivity
  linarith

end MMTax
