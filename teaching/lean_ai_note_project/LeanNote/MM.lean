import Mathlib

/-!
# Modigliani and Miller, Proposition I

Setting. One period. A finite set `S` of states. A firm produces cash flow
`X s` in state `s`. It has issued debt with face value `D`. A payoff `Y` is
priced with state prices `q`, so its price is the sum over states of
`q s * Y s`.

Claim. The value of debt plus the value of equity equals the value of the
cash flow, whatever the face value `D` is.
-/

namespace MM

variable {S : Type}

/-- Debt receives the face value `D`, or the whole cash flow if that is smaller. -/
def debtPayoff (X : S → ℝ) (D : ℝ) : S → ℝ := fun s => min (X s) D

/-- Equity receives what is left after debt is paid, and never less than zero. -/
def equityPayoff (X : S → ℝ) (D : ℝ) : S → ℝ := fun s => max (X s - D) 0

/-- State by state, the two claims add up to the cash flow. -/
theorem payoffs_add (X : S → ℝ) (D : ℝ) (s : S) :
    debtPayoff X D s + equityPayoff X D s = X s := by
  unfold debtPayoff equityPayoff
  rcases le_total (X s) D with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]; ring
  · rw [min_eq_right h, max_eq_left (by linarith)]; ring

variable [Fintype S]

/-- The price today of a payoff `Y`, given state prices `q`. -/
def price (q Y : S → ℝ) : ℝ := ∑ s, q s * Y s

/-- **Modigliani-Miller Proposition I.** -/
theorem mm_prop_one (q X : S → ℝ) (D : ℝ) :
    price q (debtPayoff X D) + price q (equityPayoff X D) = price q X := by
  unfold price
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [← mul_add, payoffs_add]

/-!
## Discussion 1. Which assumptions did the proof use?

Look at the statement of `mm_prop_one`. Nothing says the state prices are
positive. Nothing says the cash flow is positive. Nothing says `D` is positive.

Below we add the usual no arbitrage assumption that state prices are positive.
Lean accepts the theorem and then warns that the hypothesis `hq` was never
used. Put your cursor on `hq` to see the warning.

Question: which assumption does Proposition I actually use?
-/

theorem mm_prop_one_with_no_arbitrage (q X : S → ℝ) (D : ℝ) (hq : ∀ s, 0 < q s) :
    price q (debtPayoff X D) + price q (equityPayoff X D) = price q X := by
  exact mm_prop_one q X D

/-!
## Discussion 2. A result that does need the sign of state prices

Limited liability says equity is worth at least zero. This time the
hypothesis on `q` is needed. Try deleting `hq` and see where the proof fails.
-/

theorem equity_value_nonneg (q X : S → ℝ) (D : ℝ) (hq : ∀ s, 0 ≤ q s) :
    0 ≤ price q (equityPayoff X D) := by
  unfold price
  apply Finset.sum_nonneg
  intro s _
  exact mul_nonneg (hq s) (le_max_right _ _)

/-!
## Discussion 2, continued. Is the hypothesis necessary?

Deleting `hq` breaks the proof above. That alone does not show that the
result needs the hypothesis. A counterexample does. There is one state. Its
state price is minus one, the cash flow is 2 and the face value is 1. Equity
pays 1, and its price is minus one.
-/

example : price (fun _ : Unit => (-1 : ℝ)) (equityPayoff (fun _ => 2) 1) = -1 := by
  norm_num [price, equityPayoff]

/-!
## Discussion 3. Is this also Modigliani-Miller?

The next theorem compiles. Debt always receives `D` and equity receives
`X s - D`, which can be negative. The algebra works. Is this the proposition
in the textbook? What changed, and where in the file would you have to look
to notice?
-/

theorem value_additivity_without_limited_liability (q X : S → ℝ) (D : ℝ) :
    price q (fun _ => D) + price q (fun s => X s - D) = price q X := by
  unfold price
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  ring

end MM

#print axioms MM.mm_prop_one
#print axioms MM.equity_value_nonneg
#print axioms MM.value_additivity_without_limited_liability
