import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monotone comparative statics

One argument lies behind every sign result in the static tradeoff theory: the tax result and
both profit results. It is also behind Leland's results for the optimal coupon, in
`LelandTopkis.lean`.

The argument is due to Topkis (1978) and Milgrom and Shannon (1994). If raising the parameter
makes a higher choice relatively more attractive, then optimal choices rise with the parameter.
No convexity, continuity or differentiability is needed, and the optimum need not be solved for.

The choice `x` lies in any linearly ordered set and the parameter `θ` in any preordered set. The
feasible set `S` is arbitrary but must not depend on `θ`.
-/

namespace Topkis

variable {X Θ : Type*} [LinearOrder X] [Preorder Θ]

/-- `x` maximizes `f · θ` over `S`. -/
def IsArgmax (f : X → Θ → ℝ) (S : Set X) (θ : Θ) (x : X) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, f y θ ≤ f x θ

/-- Strict single crossing: if a higher choice is weakly better at a low parameter, it is
strictly better at any higher parameter. -/
def StrictSingleCrossing (f : X → Θ → ℝ) : Prop :=
  ∀ x x' θ θ', x < x' → θ < θ' → f x θ ≤ f x' θ → f x θ' < f x' θ'

/-- The mirror image: a higher parameter makes higher choices relatively less attractive. -/
def StrictSingleCrossingRev (f : X → Θ → ℝ) : Prop :=
  ∀ x x' θ θ', x < x' → θ' < θ → f x θ ≤ f x' θ → f x θ' < f x' θ'

/-- Strict increasing differences: the gain from a higher choice rises with the parameter. -/
def StrictIncDiff (f : X → Θ → ℝ) : Prop :=
  ∀ x x' θ θ', x < x' → θ < θ' → f x' θ - f x θ < f x' θ' - f x θ'

/-- Strict decreasing differences. -/
def StrictDecDiff (f : X → Θ → ℝ) : Prop :=
  ∀ x x' θ θ', x < x' → θ < θ' → f x' θ' - f x θ' < f x' θ - f x θ

/-- Weak increasing differences. -/
def IncDiff (f : X → Θ → ℝ) : Prop :=
  ∀ x x' θ θ', x ≤ x' → θ ≤ θ' → f x' θ - f x θ ≤ f x' θ' - f x θ'

variable {f : X → Θ → ℝ}

/-- Increasing differences imply single crossing. -/
theorem StrictIncDiff.singleCrossing (h : StrictIncDiff f) : StrictSingleCrossing f := by
  intro x x' θ θ' hx hθ hle; have := h x x' θ θ' hx hθ; linarith

/-- Decreasing differences imply the mirror image of single crossing. -/
theorem StrictDecDiff.singleCrossingRev (h : StrictDecDiff f) : StrictSingleCrossingRev f := by
  intro x x' θ θ' hx hθ hle; have := h x x' θ' θ hx hθ; linarith

/-- Single crossing survives a positive rescaling and a shift that may both depend on the
parameter. Increasing differences need not survive this. -/
theorem StrictSingleCrossing.affine (h : StrictSingleCrossing f) (a b : Θ → ℝ)
    (ha : ∀ θ, 0 < a θ) : StrictSingleCrossing (fun x θ => b θ + a θ * f x θ) := by
  intro x x' θ θ' hx hθ hle
  have hle' : f x θ ≤ f x' θ := by
    have := (mul_le_mul_iff_of_pos_left (ha θ)).mp (by linarith : a θ * f x θ ≤ a θ * f x' θ)
    exact this
  have := h x x' θ θ' hx hθ hle'
  have := mul_lt_mul_of_pos_left this (ha θ')
  simp only; linarith

theorem StrictSingleCrossingRev.affine (h : StrictSingleCrossingRev f) (a b : Θ → ℝ)
    (ha : ∀ θ, 0 < a θ) : StrictSingleCrossingRev (fun x θ => b θ + a θ * f x θ) := by
  intro x x' θ θ' hx hθ hle
  have hle' : f x θ ≤ f x' θ :=
    (mul_le_mul_iff_of_pos_left (ha θ)).mp (by linarith : a θ * f x θ ≤ a θ * f x' θ)
  have := h x x' θ θ' hx hθ hle'
  have := mul_lt_mul_of_pos_left this (ha θ')
  simp only; linarith

/-- **Monotone comparative statics** (Milgrom and Shannon 1994). Under strict single crossing,
every optimal choice at a lower parameter is at most every optimal choice at a higher one.

Suppose instead the optimum at the high parameter were below the optimum at the low parameter.
At the low parameter the higher choice is weakly better, so by single crossing it is strictly
better at the high parameter. That contradicts the optimality of the lower choice there. -/
theorem argmax_mono (hf : StrictSingleCrossing f) {S : Set X} {θ₁ θ₂ : Θ} (hθ : θ₁ < θ₂)
    {x₁ x₂ : X} (h₁ : IsArgmax f S θ₁ x₁) (h₂ : IsArgmax f S θ₂ x₂) : x₁ ≤ x₂ := by
  by_contra hnot
  have hlt : x₂ < x₁ := not_le.mp hnot
  have a := h₁.2 x₂ h₂.1
  have b := hf x₂ x₁ θ₁ θ₂ hlt hθ a
  have c := h₂.2 x₁ h₁.1
  linarith

/-- The mirror image: optimal choices fall as the parameter rises. -/
theorem argmax_anti (hf : StrictSingleCrossingRev f) {S : Set X} {θ₁ θ₂ : Θ} (hθ : θ₁ < θ₂)
    {x₁ x₂ : X} (h₁ : IsArgmax f S θ₁ x₁) (h₂ : IsArgmax f S θ₂ x₂) : x₂ ≤ x₁ := by
  by_contra hnot
  have hlt : x₁ < x₂ := not_le.mp hnot
  have a := h₂.2 x₁ h₁.1
  have b := hf x₁ x₂ θ₂ θ₁ hlt hθ a
  have c := h₁.2 x₂ h₂.1
  linarith

/-- **Topkis's theorem** for a linearly ordered choice. Under weak increasing differences, the
larger of two optima is optimal at the higher parameter and the smaller at the lower one. -/
theorem topkis (hf : IncDiff f) {S : Set X} {θ₁ θ₂ : Θ} (hθ : θ₁ ≤ θ₂) {x₁ x₂ : X}
    (h₁ : IsArgmax f S θ₁ x₁) (h₂ : IsArgmax f S θ₂ x₂) :
    IsArgmax f S θ₂ (max x₁ x₂) ∧ IsArgmax f S θ₁ (min x₁ x₂) := by
  rcases le_total x₁ x₂ with h | h
  · rw [max_eq_right h, min_eq_left h]; exact ⟨h₂, h₁⟩
  · rw [max_eq_left h, min_eq_right h]
    have d := hf x₂ x₁ θ₁ θ₂ h hθ
    have a := h₁.2 x₂ h₂.1
    have c := h₂.2 x₁ h₁.1
    refine ⟨⟨h₁.1, fun y hy => ?_⟩, ⟨h₂.1, fun y hy => ?_⟩⟩
    · have := h₂.2 y hy; linarith
    · have := h₁.2 y hy; linarith

/-! ### Versions restricted to a choice set and a parameter set

Economic models often define the objective only for some choices and parameters, for example a
positive coupon and a tax rate between zero and one. Single crossing is then needed only there. -/

/-- Strict single crossing for choices in `S` and parameters in `T`. -/
def StrictSingleCrossingOn (f : X → Θ → ℝ) (S : Set X) (T : Set Θ) : Prop :=
  ∀ x ∈ S, ∀ x' ∈ S, ∀ θ ∈ T, ∀ θ' ∈ T, x < x' → θ < θ' → f x θ ≤ f x' θ → f x θ' < f x' θ'

/-- The mirror image, for choices in `S` and parameters in `T`. -/
def StrictSingleCrossingRevOn (f : X → Θ → ℝ) (S : Set X) (T : Set Θ) : Prop :=
  ∀ x ∈ S, ∀ x' ∈ S, ∀ θ ∈ T, ∀ θ' ∈ T, x < x' → θ' < θ → f x θ ≤ f x' θ → f x θ' < f x' θ'

theorem argmax_mono_on {S : Set X} {T : Set Θ} (hf : StrictSingleCrossingOn f S T)
    {θ₁ θ₂ : Θ} (hT₁ : θ₁ ∈ T) (hT₂ : θ₂ ∈ T) (hθ : θ₁ < θ₂)
    {x₁ x₂ : X} (h₁ : IsArgmax f S θ₁ x₁) (h₂ : IsArgmax f S θ₂ x₂) : x₁ ≤ x₂ := by
  by_contra hnot
  have hlt : x₂ < x₁ := not_le.mp hnot
  have a := h₁.2 x₂ h₂.1
  have b := hf x₂ h₂.1 x₁ h₁.1 θ₁ hT₁ θ₂ hT₂ hlt hθ a
  have c := h₂.2 x₁ h₁.1
  linarith

theorem argmax_anti_on {S : Set X} {T : Set Θ} (hf : StrictSingleCrossingRevOn f S T)
    {θ₁ θ₂ : Θ} (hT₁ : θ₁ ∈ T) (hT₂ : θ₂ ∈ T) (hθ : θ₁ < θ₂)
    {x₁ x₂ : X} (h₁ : IsArgmax f S θ₁ x₁) (h₂ : IsArgmax f S θ₂ x₂) : x₂ ≤ x₁ := by
  by_contra hnot
  have hlt : x₁ < x₂ := not_le.mp hnot
  have a := h₂.2 x₁ h₁.1
  have b := hf x₁ h₁.1 x₂ h₂.1 θ₂ hT₂ θ₁ hT₁ hlt hθ a
  have c := h₁.2 x₂ h₂.1
  linarith

end Topkis

/-! ## The static tradeoff theory as instances -/

namespace TradeoffTopkis
open Topkis

/-- Firm value `V_U + τ D - c(D)`, with debt as the choice and the tax rate as the parameter. -/
def value (VU : ℝ) (c : ℝ → ℝ) (D τ : ℝ) : ℝ := VU + τ * D - c D

/-- The tax rate raises the gain from more debt, whatever the cost function. -/
theorem value_strictIncDiff (VU : ℝ) (c : ℝ → ℝ) : StrictIncDiff (value VU c) := by
  intro D D' τ τ' hD hτ
  unfold value
  nlinarith [mul_pos (sub_pos.mpr hD) (sub_pos.mpr hτ)]

/-- The tax comparative static, now as an instance. No assumption on `c`. -/
theorem optimal_increasing_in_tax (VU Dbar : ℝ) (c : ℝ → ℝ) {τ₁ τ₂ D₁ D₂ : ℝ} (hτ : τ₁ < τ₂)
    (h₁ : IsArgmax (value VU c) (Set.Icc 0 Dbar) τ₁ D₁)
    (h₂ : IsArgmax (value VU c) (Set.Icc 0 Dbar) τ₂ D₂) : D₁ ≤ D₂ :=
  argmax_mono (value_strictIncDiff VU c).singleCrossing hτ h₁ h₂

/-- Firm value when profit `π` can shift both unlevered value and the distress cost. -/
def valueP (VU : ℝ → ℝ) (τ : ℝ) (c : ℝ → ℝ → ℝ) (D π : ℝ) : ℝ := VU π + τ * D - c π D

/-- If higher profit lowers the incremental distress cost of debt, optimal debt rises with
profit. The hypothesis is exactly strict increasing differences. -/
theorem optimal_increasing_in_profit (VU : ℝ → ℝ) (τ Dbar : ℝ) (c : ℝ → ℝ → ℝ)
    (hc : ∀ π π' D D', π < π' → D < D' → c π' D' - c π' D < c π D' - c π D)
    {π₁ π₂ D₁ D₂ : ℝ} (hπ : π₁ < π₂)
    (h₁ : IsArgmax (valueP VU τ c) (Set.Icc 0 Dbar) π₁ D₁)
    (h₂ : IsArgmax (valueP VU τ c) (Set.Icc 0 Dbar) π₂ D₂) : D₁ ≤ D₂ := by
  have hid : StrictIncDiff (valueP VU τ c) := by
    intro D D' π π' hD hπ'; unfold valueP; have := hc π π' D D' hπ' hD; linarith
  exact argmax_mono hid.singleCrossing hπ h₁ h₂

/-- If higher profit raises the incremental distress cost, optimal debt falls with profit. -/
theorem optimal_decreasing_in_profit (VU : ℝ → ℝ) (τ Dbar : ℝ) (c : ℝ → ℝ → ℝ)
    (hc : ∀ π π' D D', π < π' → D < D' → c π D' - c π D < c π' D' - c π' D)
    {π₁ π₂ D₁ D₂ : ℝ} (hπ : π₁ < π₂)
    (h₁ : IsArgmax (valueP VU τ c) (Set.Icc 0 Dbar) π₁ D₁)
    (h₂ : IsArgmax (valueP VU τ c) (Set.Icc 0 Dbar) π₂ D₂) : D₂ ≤ D₁ := by
  have hdd : StrictDecDiff (valueP VU τ c) := by
    intro D D' π π' hD hπ'; unfold valueP; have := hc π π' D D' hπ' hD; linarith
  exact argmax_anti hdd.singleCrossingRev hπ h₁ h₂

/-- If profit enters only through unlevered value, the differences do not depend on profit,
so profit cannot change the optimum: every optimum at one profit level is optimal at all. -/
theorem optimum_unaffected_by_profit (VU : ℝ → ℝ) (τ : ℝ) (c : ℝ → ℝ) (S : Set ℝ)
    {π₁ π₂ D : ℝ} (h : IsArgmax (fun D π => VU π + τ * D - c D) S π₁ D) :
    IsArgmax (fun D π => VU π + τ * D - c D) S π₂ D := by
  refine ⟨h.1, fun y hy => ?_⟩
  have := h.2 y hy; simp only at this ⊢; linarith

end TradeoffTopkis

#print axioms Topkis.argmax_mono
#print axioms Topkis.argmax_anti
#print axioms Topkis.topkis
#print axioms TradeoffTopkis.optimal_increasing_in_tax
#print axioms TradeoffTopkis.optimal_increasing_in_profit
#print axioms TradeoffTopkis.optimal_decreasing_in_profit
#print axioms TradeoffTopkis.optimum_unaffected_by_profit
