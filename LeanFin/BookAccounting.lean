import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Book leverage under the roll forward of book equity

Book equity at the end of the year is book equity at the start, plus net income, less payouts:
`BE = BE0 + NI - Div`. Book assets equal debt plus book equity. Hold debt `D`, opening book
equity `BE0` and payouts `Div` fixed. Then higher net income gives strictly lower book leverage
`D / (D + BE)`.

This is arithmetic. It involves no optimization and no model of the firm.
-/

namespace BookAccounting

/-- With debt, opening book equity and payouts fixed, book leverage is strictly decreasing in
net income. -/
theorem book_leverage_decreasing_in_income (D BE0 Div NI NI' : ℝ) (hD : 0 < D)
    (hA : 0 < D + (BE0 + NI - Div)) (h : NI < NI') :
    D / (D + (BE0 + NI' - Div)) < D / (D + (BE0 + NI - Div)) := by
  apply div_lt_div_of_pos_left hD hA
  linarith

end BookAccounting

#print axioms BookAccounting.book_leverage_decreasing_in_income
