import LeanFin.LelandODE
import LeanFin.LelandLeverage
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Leland (1994): book leverage, market leverage and profitability

Book assets record what was spent in the past, at cost. They are not a current value. So let the
firm have installed capital at historical cost `K`, and let `V` be the current value of its
assets. Profitability is `V` relative to `K`.

Two timings are compared.

*Debt chosen after profitability is known.* The firm issues the optimal debt `Dopt` at the
current `V`. Then book leverage `Dopt / K` rises strictly with `V`
(`book_leverage_increasing_in_value`) and market leverage `Dopt / vopt` does not depend on `V`
(`market_leverage_indep_of_value`).

*Debt chosen before profitability is known.* The coupon `C` and the book value of debt `P` are
fixed. Book leverage `P / K` then does not involve `V` at all. Market leverage, measured as book
debt over book debt plus the market value of equity, falls strictly as `V` rises
(`market_leverage_decreasing_predetermined`). This uses that equity value is strictly increasing
in `V` above the default boundary (`equity_strictMonoOn`).
-/

namespace Leland
open Real

section
variable {r s2 α τ V V' K : ℝ}

/-- Optimal debt is proportional to asset value. -/
theorem Dopt_proportional (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) : Dopt r s2 α τ V = V * Dopt r s2 α τ 1 := by
  rw [Dopt_eq hr hs hα hτ0 hτ1 hV, Dopt_eq hr hs hα hτ0 hτ1 one_pos]
  ring

/-- Optimal debt per unit of asset value is positive. -/
theorem Dopt_one_pos (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) : 0 < Dopt r s2 α τ 1 := by
  rw [Dopt_eq hr hs hα0 hτ0 hτ1 one_pos]
  have hX := expo_pos hr hs
  have hb := bb_pos hα0 hτ0 hτ1
  have hφ := phi_pos hb hX
  have h1t : 0 < 1 - τ := by linarith
  have h1a : 0 ≤ (1 - α) * (1 - τ) := mul_nonneg (by linarith) h1t.le
  have hbX : 0 < bb α τ * (1 + expo r s2) := mul_pos hb (by linarith)
  have hy : 0 < bb α τ * expo r s2 := mul_pos hb hX
  positivity

/-- Debt chosen after profitability is known: book leverage, optimal debt over the historical
cost of capital, rises strictly with asset value. -/
theorem book_leverage_increasing_in_value (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hK : 0 < K) (hV : 0 < V) (hVV : V < V') :
    Dopt r s2 α τ V / K < Dopt r s2 α τ V' / K := by
  have hV' : 0 < V' := hV.trans hVV
  rw [Dopt_proportional hr hs hα0 hτ0 hτ1 hV, Dopt_proportional hr hs hα0 hτ0 hτ1 hV']
  apply div_lt_div_of_pos_right _ hK
  exact mul_lt_mul_of_pos_right hVV (Dopt_one_pos hr hs hα0 hα1 hτ0 hτ1)

/-- Book leverage at issuance is a positive constant times asset value over historical cost. The
constant `Dopt r s2 α τ 1` depends only on the financing parameters. -/
theorem book_leverage_eq (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) : Dopt r s2 α τ V / K = Dopt r s2 α τ 1 * (V / K) := by
  rw [Dopt_proportional hr hs hα hτ0 hτ1 hV]
  ring

/-- Firms with the same financing parameters and possibly different historical costs: book leverage
at issuance is ordered as asset value over historical cost. -/
theorem book_leverage_lt_iff {V₁ V₂ K₁ K₂ : ℝ} (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV₁ : 0 < V₁) (hV₂ : 0 < V₂) :
    Dopt r s2 α τ V₁ / K₁ < Dopt r s2 α τ V₂ / K₂ ↔ V₁ / K₁ < V₂ / K₂ := by
  rw [book_leverage_eq hr hs hα0 hτ0 hτ1 hV₁, book_leverage_eq hr hs hα0 hτ0 hτ1 hV₂]
  exact mul_lt_mul_iff_right₀ (Dopt_one_pos hr hs hα0 hα1 hτ0 hτ1)

/-- Debt chosen after profitability is known: market leverage does not depend on asset value. -/
theorem market_leverage_indep_of_value (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hV : 0 < V) (hV' : 0 < V') :
    Lopt r s2 α τ V = Lopt r s2 α τ V' := by
  rw [Lopt_eq hr hs hα hτ0 hτ1 hV, Lopt_eq hr hs hα hτ0 hτ1 hV']

end

section
variable {r s2 τ C V V' P : ℝ}

/-- With the boundary (14), the derivative of equity value is `1 - (V / VB) ^ (-X - 1)`. -/
lemma equity_deriv (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) (hV : 0 < V) :
    HasDerivAt (equity r s2 τ C (VBstar r s2 τ C))
      (1 - (V / VBstar r s2 τ C) ^ (-expo r s2 - 1)) V := by
  have hB : 0 < VBstar r s2 τ C := VBstar_pos hr hs hτ hC
  have hX := expo_pos hr hs
  have hf : equity r s2 τ C (VBstar r s2 τ C)
      = gen (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VBstar r s2 τ C) (VBstar r s2 τ C) (expo r s2) := by
    funext v; unfold equity gen; ring
  have h := gen_hasDerivAt (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VBstar r s2 τ C) (expo r s2) hB hV
  rw [hf]
  convert h using 1
  unfold gen1
  have e : ((1 - τ) * C / r - VBstar r s2 τ C) * (1 / VBstar r s2 τ C * -expo r s2) = -1 := by
    have h1t : 0 < 1 - τ := by linarith
    unfold VBstar
    field_simp
    ring
  generalize (V / VBstar r s2 τ C) ^ (-expo r s2 - 1) = p
  linear_combination (-p) * e

/-- With the boundary (14), equity value is strictly increasing in asset value above the
boundary. -/
theorem equity_strictMonoOn (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) :
    StrictMonoOn (equity r s2 τ C (VBstar r s2 τ C)) (Set.Ici (VBstar r s2 τ C)) := by
  have hB : 0 < VBstar r s2 τ C := VBstar_pos hr hs hτ hC
  have hX := expo_pos hr hs
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro x hx
    exact (equity_deriv hr hs hτ hC (hB.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hB.trans hx
    rw [(equity_deriv hr hs hτ hC hx0).deriv, sub_pos]
    have h1 : 1 < x / VBstar r s2 τ C := (one_lt_div hB).mpr hx
    exact rpow_lt_one_of_one_lt_of_neg h1 (by linarith)

/-- Debt chosen before profitability is known: with the coupon and the book value of debt fixed,
market leverage (book debt over book debt plus market equity) falls strictly as asset value
rises. -/
theorem market_leverage_decreasing_predetermined (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1)
    (hC : 0 < C) (hP : 0 < P) (hV : VBstar r s2 τ C ≤ V) (hVV : V < V') :
    P / (P + equity r s2 τ C (VBstar r s2 τ C) V')
      < P / (P + equity r s2 τ C (VBstar r s2 τ C) V) := by
  have hB : 0 < VBstar r s2 τ C := VBstar_pos hr hs hτ hC
  have hE := equity_nonneg hr hs hτ hC (hB.trans_le hV)
  have hmono := equity_strictMonoOn hr hs hτ hC (Set.mem_Ici.mpr hV)
    (Set.mem_Ici.mpr (hV.trans hVV.le)) hVV
  apply div_lt_div_of_pos_left hP (by linarith) (by linarith)

end
end Leland

#print axioms Leland.book_leverage_eq
#print axioms Leland.book_leverage_lt_iff
#print axioms Leland.book_leverage_increasing_in_value
#print axioms Leland.market_leverage_indep_of_value
#print axioms Leland.equity_strictMonoOn
#print axioms Leland.market_leverage_decreasing_predetermined
