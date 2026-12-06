import Mathlib

/-!
# A first example

Paste this whole file into the Lean editor. It should compile with no errors.
Section 2 of the note explains every line.
-/

/-- Net present value of a project that costs `I` today and pays `C` in one period. -/
noncomputable def npv (I C r : ℝ) : ℝ := -I + C / (1 + r)

/-- If the payoff exceeds the outlay grown at the discount rate, the net
present value is positive. -/
theorem npv_pos (I C r : ℝ) (hr : -1 < r) (h : I * (1 + r) < C) : 0 < npv I C r := by
  unfold npv
  have h1 : 0 < 1 + r := by linarith
  have h2 : C / (1 + r) * (1 + r) = C := by field_simp
  nlinarith

#print axioms npv_pos

/-- Without the hypothesis `-1 < r` the claim is false. Take an outlay of 1,
a payoff of 0 and a discount rate of minus 2. The other hypothesis holds, and
the net present value is negative. -/
example : (1 : ℝ) * (1 + (-2)) < 0 ∧ ¬ (0 < npv 1 0 (-2)) := by
  unfold npv; norm_num
