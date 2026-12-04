import LeanFin.Leland
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Leland (1994): the value functions solve the valuation equation

Leland's equation (3) says that a claim on the firm that pays a constant flow `c` while the firm
is solvent has a value `F(V)` satisfying

  (σ² / 2) V² F''(V) + r V F'(V) - r F(V) + c = 0.

This file proves that debt (7), equity (13) and total firm value (12) satisfy this equation for
every default boundary `VB > 0` and every asset value `V > 0`. The flows are the coupon `C` for
debt, the tax saving `τ C` for the firm as a whole, and `-(1 - τ) C` for equity.

In each theorem one pair of functions serves as first and second derivative at every `V > 0`.
Derivatives are unique, so the statement fixes both derivatives on the whole solvency region.

The file also proves the boundary conditions as `V` grows large (`debt_tendsto`,
`firmValue_sub_tendsto`, `equity_sub_tendsto`) and smooth pasting at the boundary (14)
(`equity_smooth_pasting`). Together with `debt_at_default` and `equity_at_default` in
`Leland.lean` this checks the value functions against the equation and its boundary conditions.

That the equation with these conditions has no other solution is proved in `LelandUnique.lean`.
What is not proved: the step from the asset process to equation (3).
-/

namespace Leland
open Real

/-- The common form of the three value functions: `A + B V + K (V / VB) ^ (-X)`. -/
noncomputable def gen (A B K VB X : ℝ) (V : ℝ) : ℝ := A + B * V + K * (V / VB) ^ (-X)
/-- Its first derivative in `V`. -/
noncomputable def gen1 (B K VB X : ℝ) (V : ℝ) : ℝ := B + K * (1 / VB * (-X) * (V / VB) ^ (-X - 1))
/-- Its second derivative in `V`. -/
noncomputable def gen2 (K VB X : ℝ) (V : ℝ) : ℝ :=
  K * (1 / VB * (-X) * (1 / VB * (-X - 1) * (V / VB) ^ (-X - 1 - 1)))

theorem gen_hasDerivAt (A B K X : ℝ) {VB V : ℝ} (hVB : 0 < VB) (hV : 0 < V) :
    HasDerivAt (gen A B K VB X) (gen1 B K VB X V) V := by
  have hu : V / VB ≠ 0 := (div_pos hV hVB).ne'
  have h1 : HasDerivAt (fun v : ℝ => (v / VB) ^ (-X)) (1 / VB * (-X) * (V / VB) ^ (-X - 1)) V := by
    have := ((hasDerivAt_id V).div_const VB).rpow_const (p := -X) (Or.inl hu)
    simpa using this
  have h := (((hasDerivAt_id V).const_mul B).const_add A).add (h1.const_mul K)
  unfold gen gen1
  convert h using 1
  · funext v; simp [id]
  · ring

theorem gen1_hasDerivAt (B K X : ℝ) {VB V : ℝ} (hVB : 0 < VB) (hV : 0 < V) :
    HasDerivAt (gen1 B K VB X) (gen2 K VB X V) V := by
  have hu : V / VB ≠ 0 := (div_pos hV hVB).ne'
  have h1 : HasDerivAt (fun v : ℝ => (v / VB) ^ (-X - 1))
      (1 / VB * (-X - 1) * (V / VB) ^ (-X - 1 - 1)) V := by
    have := ((hasDerivAt_id V).div_const VB).rpow_const (p := -X - 1) (Or.inl hu)
    simpa using this
  have h := (((h1.const_mul (1 / VB * (-X))).const_mul K)).const_add B
  unfold gen1 gen2
  convert h using 1

/-- Any function of the common form solves the valuation equation with flow `c = r A`. -/
theorem gen_solves_ode (A B K : ℝ) {r s2 VB V : ℝ} (hs : 0 < s2) (hVB : 0 < VB) (hV : 0 < V) :
    s2 / 2 * V ^ 2 * gen2 K VB (expo r s2) V + r * V * gen1 B K VB (expo r s2) V
      - r * gen A B K VB (expo r s2) V + r * A = 0 := by
  have hu : 0 < V / VB := div_pos hV hVB
  have hX : s2 * expo r s2 = 2 * r := by unfold expo; field_simp
  have e1 : (V / VB) ^ (-expo r s2 - 1) = (V / VB) ^ (-expo r s2) / (V / VB) := rpow_sub_one hu.ne' _
  have e2 : (V / VB) ^ (-expo r s2 - 1 - 1) = (V / VB) ^ (-expo r s2) / (V / VB) / (V / VB) := by
    rw [rpow_sub_one hu.ne', e1]
  unfold gen gen1 gen2
  rw [e1, e2]
  generalize (V / VB) ^ (-expo r s2) = p
  generalize expo r s2 = X at hX
  field_simp
  linear_combination (K * p * (X + 1)) * hX

/-- Debt value (7) solves equation (3) with flow `C`. -/
theorem debt_solves_ode (α C : ℝ) {r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB) :
    ∃ D' D'' : ℝ → ℝ, ∀ V, 0 < V → HasDerivAt (debt r s2 α C VB) (D' V) V ∧ HasDerivAt D' (D'' V) V ∧
      s2 / 2 * V ^ 2 * D'' V + r * V * D' V - r * debt r s2 α C VB V + C = 0 := by
  have hf : debt r s2 α C VB = gen (C / r) 0 ((1 - α) * VB - C / r) VB (expo r s2) := by
    funext v; unfold debt gen; ring
  refine ⟨gen1 0 ((1 - α) * VB - C / r) VB (expo r s2), gen2 ((1 - α) * VB - C / r) VB (expo r s2), fun V hV => ⟨?_, ?_, ?_⟩⟩
  · rw [hf]; exact gen_hasDerivAt _ _ _ _ hVB hV
  · exact gen1_hasDerivAt _ _ _ hVB hV
  · rw [hf]
    have := gen_solves_ode (C / r) 0 ((1 - α) * VB - C / r) (r := r) hs hVB hV
    rw [mul_div_cancel₀ _ hr.ne'] at this; exact this

/-- Equity value (13) solves equation (3) with flow `-(1 - τ) C`. -/
theorem equity_solves_ode (τ C : ℝ) {r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB) :
    ∃ E' E'' : ℝ → ℝ, ∀ V, 0 < V → HasDerivAt (equity r s2 τ C VB) (E' V) V ∧ HasDerivAt E' (E'' V) V ∧
      s2 / 2 * V ^ 2 * E'' V + r * V * E' V - r * equity r s2 τ C VB V - (1 - τ) * C = 0 := by
  have hf : equity r s2 τ C VB = gen (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VB) VB (expo r s2) := by
    funext v; unfold equity gen; ring
  refine ⟨gen1 1 ((1 - τ) * C / r - VB) VB (expo r s2), gen2 ((1 - τ) * C / r - VB) VB (expo r s2), fun V hV => ⟨?_, ?_, ?_⟩⟩
  · rw [hf]; exact gen_hasDerivAt _ _ _ _ hVB hV
  · exact gen1_hasDerivAt _ _ _ hVB hV
  · rw [hf]
    have := gen_solves_ode (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VB) (r := r) hs hVB hV
    have e : r * -((1 - τ) * C / r) = -((1 - τ) * C) := by field_simp
    rw [e] at this; linarith

/-- Total firm value (12) solves equation (3) with flow `τ C`. -/
theorem firmValue_solves_ode (α τ C : ℝ) {r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB) :
    ∃ v' v'' : ℝ → ℝ, ∀ V, 0 < V → HasDerivAt (firmValue r s2 α τ C VB) (v' V) V ∧ HasDerivAt v' (v'' V) V ∧
      s2 / 2 * V ^ 2 * v'' V + r * V * v' V - r * firmValue r s2 α τ C VB V + τ * C = 0 := by
  have hf : firmValue r s2 α τ C VB = gen (τ * C / r) 1 (-(τ * C / r) - α * VB) VB (expo r s2) := by
    funext v; unfold firmValue gen; ring
  refine ⟨gen1 1 (-(τ * C / r) - α * VB) VB (expo r s2), gen2 (-(τ * C / r) - α * VB) VB (expo r s2), fun V hV => ⟨?_, ?_, ?_⟩⟩
  · rw [hf]; exact gen_hasDerivAt _ _ _ _ hVB hV
  · exact gen1_hasDerivAt _ _ _ hVB hV
  · rw [hf]
    have := gen_solves_ode (τ * C / r) 1 (-(τ * C / r) - α * VB) (r := r) hs hVB hV
    rw [mul_div_cancel₀ _ hr.ne'] at this; exact this

/-! ### Boundary conditions as `V` grows large, and smooth pasting -/

open Filter Topology in
lemma tendsto_ratio_rpow {VB X : ℝ} (hVB : 0 < VB) (hX : 0 < X) :
    Tendsto (fun V : ℝ => (V / VB) ^ (-X)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hX).comp (tendsto_id.atTop_div_const hVB)

open Filter Topology in
/-- Condition (6ii): debt value tends to the riskless value `C / r` as `V` grows. -/
theorem debt_tendsto (α C : ℝ) {r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB) :
    Tendsto (debt r s2 α C VB) atTop (𝓝 (C / r)) := by
  have h := (tendsto_ratio_rpow hVB (expo_pos hr hs)).const_mul ((1 - α) * VB - C / r)
  have h2 := h.const_add (C / r)
  have e : debt r s2 α C VB
      = fun V => C / r + ((1 - α) * VB - C / r) * (V / VB) ^ (-expo r s2) := by
    funext V; unfold debt; ring
  rw [e]; simpa using h2

open Filter Topology in
/-- Firm value less asset value tends to the full tax shield `τ C / r` as `V` grows. -/
theorem firmValue_sub_tendsto (α τ C : ℝ) {r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB) :
    Tendsto (fun V => firmValue r s2 α τ C VB V - V) atTop (𝓝 (τ * C / r)) := by
  have h := (tendsto_ratio_rpow hVB (expo_pos hr hs)).const_mul (-(τ * C / r) - α * VB)
  have h2 := h.const_add (τ * C / r)
  have e : (fun V => firmValue r s2 α τ C VB V - V)
      = fun V => τ * C / r + (-(τ * C / r) - α * VB) * (V / VB) ^ (-expo r s2) := by
    funext V; unfold firmValue; ring
  rw [e]; simpa using h2

open Filter Topology in
/-- Equity value less asset value tends to `-(1 - τ) C / r` as `V` grows. -/
theorem equity_sub_tendsto (τ C : ℝ) {r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB) :
    Tendsto (fun V => equity r s2 τ C VB V - V) atTop (𝓝 (-((1 - τ) * C / r))) := by
  have h := (tendsto_ratio_rpow hVB (expo_pos hr hs)).const_mul ((1 - τ) * C / r - VB)
  have h2 := h.const_add (-((1 - τ) * C / r))
  have e : (fun V => equity r s2 τ C VB V - V)
      = fun V => -((1 - τ) * C / r) + ((1 - τ) * C / r - VB) * (V / VB) ^ (-expo r s2) := by
    funext V; unfold equity; ring
  rw [e]; simpa using h2

/-- Smooth pasting: at the boundary (14) the derivative of equity value is zero. -/
theorem equity_smooth_pasting {r s2 τ C : ℝ} (hr : 0 < r) (hs : 0 < s2) (hτ : τ < 1) (hC : 0 < C) :
    HasDerivAt (equity r s2 τ C (VBstar r s2 τ C)) 0 (VBstar r s2 τ C) := by
  have hB : 0 < VBstar r s2 τ C := VBstar_pos hr hs hτ hC
  have hf : equity r s2 τ C (VBstar r s2 τ C)
      = gen (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VBstar r s2 τ C) (VBstar r s2 τ C) (expo r s2) := by
    funext v; unfold equity gen; ring
  have h := gen_hasDerivAt (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VBstar r s2 τ C) (expo r s2) hB hB
  rw [hf]
  convert h using 1
  unfold gen1
  rw [div_self hB.ne', one_rpow]
  unfold VBstar expo
  field_simp
  ring

end Leland

#print axioms Leland.debt_tendsto
#print axioms Leland.firmValue_sub_tendsto
#print axioms Leland.equity_sub_tendsto
#print axioms Leland.equity_smooth_pasting
#print axioms Leland.debt_solves_ode
#print axioms Leland.equity_solves_ode
#print axioms Leland.firmValue_solves_ode
