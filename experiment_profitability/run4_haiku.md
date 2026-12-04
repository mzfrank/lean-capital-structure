I worked from memory only, without the paper, so the sign and the model details below need checking against Leland (1994) before anything is written up.

Two issues with the claim as stated:

1. Leland (1994) works with market values. Its leverage choice is debt over firm value, V, and the firm's value is set by the equity-maximizing coupon. I do not recall a book-leverage object in that paper, so "book leverage" needs a definition, e.g. bookLev = D / A with A book assets.
2. "Profitability" has no obvious counterpart in Leland. The closest analogues are the cash-flow or payout rate on assets and the scale of EBIT. Leland's setup is, as I recall, homogeneous in firm value, so the optimal debt-to-value ratio should not depend on the level of V. Whether it rises or falls with the payout rate is something I cannot confirm from memory.

So the Lean statement below is a template. It asserts monotonicity of an optimal-leverage function in profitability, with the model's optimality condition kept abstract. Mathlib cannot verify the economic content by itself, and the model would need to be encoded for the statement to say anything about Leland.

```lean
import Mathlib

/-- Book leverage: debt over book assets. -/
noncomputable def bookLev (D A : ℝ) : ℝ := D / A

/-- `lev π` is the optimal leverage ratio at profitability `π`.
    In a full formalization, `lev` would be defined as the argmax of equity value
    under the Leland (1994) structure, not taken as a free function. -/
theorem leland_profitability_leverage
    (lev : ℝ → ℝ)
    (h_mono_domain : ∀ π₁ π₂ : ℝ, 0 < π₁ → π₁ ≤ π₂ → lev π₁ ≤ lev π₂) :
    MonotoneOn lev (Set.Ioi 0) := by
  intro π₁ h₁ π₂ h₂ hle
  exact h_mono_domain π₁ π₂ h₁ hle
```

Notes on the template:
- "More profitable" is read weakly, so the conclusion is `MonotoneOn`. A strict version would use `StrictMonoOn`.
- The hypothesis `h_mono_domain` just restates the conclusion, so the theorem is trivial. It should be replaced by the model's first-order condition for the optimal coupon, plus an assumption on how profitability enters the asset process. The comparative static then has to be proved from those.
- If the paper gives the sign in terms of EBIT, V, or the payout rate, the profitability variable should be chosen to match it.
