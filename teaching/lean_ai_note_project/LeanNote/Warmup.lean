import Mathlib

/-!
# Warm up. Statement practice

Your job in this file is NOT to follow the proofs.
For each statement, write one sentence of ordinary mathematics or finance
that says the same thing. Everything before `:= by` is the statement.
Everything after it is the proof, which Lean has already checked.

How to parse a statement:

  theorem name (objects) (hypotheses) : conclusion := by proof

Items in round brackets before the colon are what we are given.
The expression after the colon is what is claimed.
-/

/-- Statement 1. -/
theorem statement_one (a b : ℝ) (h : a ≤ b) : a ≤ (a + b) / 2 := by
  linarith

/-- Statement 2. Here `S` is a stock price at maturity and `K` is a strike. -/
theorem statement_two (S K : ℝ) : max (S - K) 0 - max (K - S) 0 = S - K := by
  rcases le_total S K with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring

/-- Statement 3. Here `I` is an outlay today, `CF` is a cash flow next
period, and `r` is a discount rate. -/
theorem statement_three (I CF r : ℝ) (hr : 0 < r) :
    0 < CF / (1 + r) - I ↔ I * (1 + r) < CF := by
  have h : (0 : ℝ) < 1 + r := by linarith
  have e : CF / (1 + r) * (1 + r) = CF := by field_simp
  constructor
  · intro h1
    nlinarith [mul_pos h1 h]
  · intro h1
    nlinarith

/-- Statement 4. Note the order of "for all" and "there exists". -/
theorem statement_four :
    ∀ r : ℝ, 0 < r → ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d * (1 + r) = 1 := by
  intro r hr
  have h : (0 : ℝ) < 1 + r := by linarith
  refine ⟨1 / (1 + r), div_pos one_pos h, ?_, by field_simp⟩
  exact (div_lt_one h).mpr (by linarith)

/-- Statement 5. Lean accepts this. Should you be impressed?
What does it tell you about how to audit hypotheses? -/
theorem statement_five (x : ℝ) (h₁ : x < 0) (h₂ : 0 < x) : x = 42 := by
  linarith
