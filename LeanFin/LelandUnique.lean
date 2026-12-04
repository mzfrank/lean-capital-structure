import LeanFin.LelandODE

/-!
# Leland (1994): the valuation equation has no other solution

`LelandODE.lean` shows that Leland's formulas for debt, equity and firm value solve his valuation
equation (3) and satisfy its boundary conditions. This file shows the converse. Any function that
solves the equation above the default boundary and satisfies the same two boundary conditions is
Leland's formula.

The proof has two parts.

* `ode_general_solution`. Every solution of the equation on `V > VB` has the form
  `c/r + A₁ V + A₂ V^(-X)`. This is Leland's equation (4). The argument is reduction of order.
  Let `W = V F' - (F - c/r)`. The equation says that `W V^X` has derivative zero, so it is a
  constant `k`. Then `(F - c/r)/V + k/(X+1) V^(-X-1)` also has derivative zero.
* `gen_unique`. The condition as `V` grows large fixes `A₁`, and the condition at the boundary
  fixes `A₂`.

No probability is used. The step from the asset process to equation (3) is not part of this file.
-/

namespace Leland
open Real Set Filter Topology

/-- **Leland's equation (4).** Every solution of the valuation equation with flow `c` on
`V > VB` is `c/r + A₁ V + A₂ V^(-X)` for two constants. -/
theorem ode_general_solution {r s2 c VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB)
    {F F' F'' : ℝ → ℝ}
    (hF : ∀ V, VB < V → HasDerivAt F (F' V) V)
    (hF' : ∀ V, VB < V → HasDerivAt F' (F'' V) V)
    (hode : ∀ V, VB < V → s2 / 2 * V ^ 2 * F'' V + r * V * F' V - r * F V + c = 0) :
    ∃ A₁ A₂ : ℝ, ∀ V, VB < V → F V = c / r + A₁ * V + A₂ * V ^ (-expo r s2) := by
  obtain ⟨X, hXdef⟩ : ∃ X, X = expo r s2 := ⟨_, rfl⟩
  have hX : 0 < X := by rw [hXdef]; exact expo_pos hr hs
  have hsX : s2 * X = 2 * r := by rw [hXdef]; unfold expo; field_simp
  rw [← hXdef]
  have hpre : IsPreconnected (Ioi VB) := isPreconnected_Ioi
  -- Step 1: W V^X is constant, where W = V F' - (F - c/r)
  have hW : ∀ V, VB < V →
      HasDerivAt (fun V => V * F' V - (F V - c / r)) (V * F'' V) V := by
    intro V hV
    have h1 := (hasDerivAt_id' V).mul (hF' V hV)
    have h2 := (hF V hV).sub_const (c / r)
    have h := h1.sub h2
    convert h using 1
    ring
  have hP : ∀ V, VB < V →
      HasDerivAt (fun V => (V * F' V - (F V - c / r)) * V ^ X) 0 V := by
    intro V hV
    have hV0 : 0 < V := hVB.trans hV
    have hp := hasDerivAt_rpow_const (p := X) (Or.inl hV0.ne')
    have h := (hW V hV).mul hp
    convert h using 1
    have e1 : V ^ (X - 1) = V ^ X / V := rpow_sub_one hV0.ne' _
    rw [e1]
    have hrc : r * (c / r) = c := by field_simp
    have hrW : r * (V * F' V - (F V - c / r)) = r * V * F' V - r * F V + c := by
      linear_combination hrc
    have hkey : V ^ 2 * F'' V + X * (V * F' V - (F V - c / r)) = 0 := by
      have h0 := hode V hV
      have : s2 / 2 * (V ^ 2 * F'' V + X * (V * F' V - (F V - c / r))) = 0 := by
        have e : s2 / 2 * (X * (V * F' V - (F V - c / r)))
            = r * (V * F' V - (F V - c / r)) := by
          have : s2 / 2 * X = r := by linarith
          calc s2 / 2 * (X * (V * F' V - (F V - c / r)))
              = (s2 / 2 * X) * (V * F' V - (F V - c / r)) := by ring
            _ = r * (V * F' V - (F V - c / r)) := by rw [this]
        rw [mul_add, e, hrW]; linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    clear hrW h
    generalize V * F' V - (F V - c / r) = w at hkey ⊢
    have e : V * F'' V * V ^ X + w * (X * (V ^ X / V))
        = V ^ X / V * (V ^ 2 * F'' V + X * w) := by field_simp
    rw [e, hkey, mul_zero]
  have hV0 : VB < VB + 1 := by linarith
  have hPconst : ∀ V, VB < V → (V * F' V - (F V - c / r)) * V ^ X
      = ((VB + 1) * F' (VB + 1) - (F (VB + 1) - c / r)) * (VB + 1) ^ X := by
    intro V hV
    exact isOpen_Ioi.is_const_of_deriv_eq_zero hpre
      (fun x hx => (hP x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hP x hx).deriv) hV hV0
  obtain ⟨k, hk⟩ : ∃ k, k = ((VB + 1) * F' (VB + 1) - (F (VB + 1) - c / r)) * (VB + 1) ^ X :=
    ⟨_, rfl⟩
  have hWk : ∀ V, VB < V → V * F' V - (F V - c / r) = k * V ^ (-X) := by
    intro V hV
    have hV0 : 0 < V := hVB.trans hV
    have hpow : 0 < V ^ X := rpow_pos_of_pos hV0 X
    have := hPconst V hV
    rw [← hk] at this
    rw [rpow_neg hV0.le, ← this, mul_assoc, mul_inv_cancel₀ hpow.ne', mul_one]
  -- Step 2: (F - c/r)/V + k/(X+1) V^(-X-1) is constant
  have hQ : ∀ V, VB < V →
      HasDerivAt (fun V => (F V - c / r) / V + k / (X + 1) * V ^ (-X - 1)) 0 V := by
    intro V hV
    have hV0 : 0 < V := hVB.trans hV
    have h1 := ((hF V hV).sub_const (c / r)).div (hasDerivAt_id' V) hV0.ne'
    have hp := hasDerivAt_rpow_const (p := -X - 1) (Or.inl hV0.ne')
    have h := h1.add (hp.const_mul (k / (X + 1)))
    convert h using 1
    have e1 : V ^ (-X - 1 - 1) = V ^ (-X) / V / V := by
      rw [rpow_sub_one hV0.ne', rpow_sub_one hV0.ne']
    have hw : F' V * V - (F V - c / r) * 1 = k * V ^ (-X) := by
      rw [mul_one, mul_comm]; exact hWk V hV
    rw [e1, hw]
    have hX1 : X + 1 ≠ 0 := by linarith
    generalize V ^ (-X) = q
    field_simp
    ring
  have hQconst : ∀ V, VB < V → (F V - c / r) / V + k / (X + 1) * V ^ (-X - 1)
      = (F (VB + 1) - c / r) / (VB + 1) + k / (X + 1) * (VB + 1) ^ (-X - 1) := by
    intro V hV
    exact isOpen_Ioi.is_const_of_deriv_eq_zero hpre
      (fun x hx => (hQ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hQ x hx).deriv) hV hV0
  refine ⟨(F (VB + 1) - c / r) / (VB + 1) + k / (X + 1) * (VB + 1) ^ (-X - 1), -(k / (X + 1)),
    fun V hV => ?_⟩
  have hV0 : 0 < V := hVB.trans hV
  have := hQconst V hV
  rw [← this, rpow_sub_one hV0.ne']
  field_simp
  ring

/-- **Uniqueness.** A solution of the valuation equation with flow `r A` on `V > VB` that
behaves like `A + B V` as `V` grows large, and that tends to `A + B VB + K` at the boundary, is
the function `A + B V + K (V/VB)^(-X)`. -/
theorem gen_unique {A B K r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB)
    {F F' F'' : ℝ → ℝ}
    (hF : ∀ V, VB < V → HasDerivAt F (F' V) V)
    (hF' : ∀ V, VB < V → HasDerivAt F' (F'' V) V)
    (hode : ∀ V, VB < V → s2 / 2 * V ^ 2 * F'' V + r * V * F' V - r * F V + r * A = 0)
    (hinf : Tendsto (fun V => F V - B * V) atTop (𝓝 A))
    (hbdy : Tendsto F (𝓝[>] VB) (𝓝 (A + B * VB + K))) :
    ∀ V, VB < V → F V = gen A B K VB (expo r s2) V := by
  obtain ⟨A₁, A₂, h⟩ := ode_general_solution hr hs hVB hF hF' hode
  have hX := expo_pos hr hs
  rw [mul_div_cancel_left₀ _ hr.ne'] at h
  -- the condition for large V fixes A₁
  have hA1 : A₁ = B := by
    have hev : (fun V => F V - B * V - A) =ᶠ[atTop]
        fun V => (A₁ - B) * V + A₂ * V ^ (-expo r s2) := by
      filter_upwards [eventually_gt_atTop VB] with V hV
      rw [h V hV]; ring
    have h0 : Tendsto (fun V => F V - B * V - A) atTop (𝓝 0) := by
      have := hinf.sub_const A
      simpa using this
    have h1 := h0.congr' hev
    have h2 : Tendsto (fun V : ℝ => A₂ * V ^ (-expo r s2)) atTop (𝓝 0) := by
      have := (tendsto_rpow_neg_atTop hX).const_mul A₂
      simpa using this
    have h3 : Tendsto (fun V : ℝ => (A₁ - B) * V) atTop (𝓝 0) := by
      have := h1.sub h2
      simpa using this
    by_contra hne
    have hne' : A₁ - B ≠ 0 := sub_ne_zero.mpr hne
    have h4 := h3.const_mul (1 / (A₁ - B))
    have e : (fun V : ℝ => 1 / (A₁ - B) * ((A₁ - B) * V)) = fun V => V := by
      funext V; field_simp
    rw [e, mul_zero] at h4
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_id _ h4
  subst hA1
  -- the condition at the boundary fixes A₂
  have hA2 : A₂ * VB ^ (-expo r s2) = K := by
    have hcont : ContinuousAt (fun V : ℝ => A + A₁ * V + A₂ * V ^ (-expo r s2)) VB :=
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).add
        (continuousAt_const.mul (continuousAt_rpow_const _ _ (Or.inl hVB.ne')))
    have h1 : Tendsto (fun V : ℝ => A + A₁ * V + A₂ * V ^ (-expo r s2)) (𝓝[>] VB)
        (𝓝 (A + A₁ * VB + A₂ * VB ^ (-expo r s2))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : F =ᶠ[𝓝[>] VB] fun V => A + A₁ * V + A₂ * V ^ (-expo r s2) := by
      filter_upwards [self_mem_nhdsWithin] with V hV
      exact h V hV
    have h2 := hbdy.congr' hev
    have := tendsto_nhds_unique h1 h2
    linarith
  intro V hV
  have hV0 : 0 < V := hVB.trans hV
  have hpB : 0 < VB ^ (-expo r s2) := rpow_pos_of_pos hVB _
  rw [h V hV]
  unfold gen
  rw [div_rpow hV0.le hVB.le, ← hA2]
  field_simp

/-- Debt value (7) is the only solution of equation (3) with flow `C` that equals `(1 - α) VB`
at the boundary and tends to `C / r` as asset value grows. -/
theorem debt_unique (α C : ℝ) {r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB)
    {F F' F'' : ℝ → ℝ}
    (hF : ∀ V, VB < V → HasDerivAt F (F' V) V)
    (hF' : ∀ V, VB < V → HasDerivAt F' (F'' V) V)
    (hode : ∀ V, VB < V → s2 / 2 * V ^ 2 * F'' V + r * V * F' V - r * F V + C = 0)
    (hinf : Tendsto F atTop (𝓝 (C / r)))
    (hbdy : Tendsto F (𝓝[>] VB) (𝓝 ((1 - α) * VB))) :
    ∀ V, VB < V → F V = debt r s2 α C VB V := by
  have hf : debt r s2 α C VB = gen (C / r) 0 ((1 - α) * VB - C / r) VB (expo r s2) := by
    funext v; unfold debt gen; ring
  rw [hf]
  refine gen_unique hr hs hVB hF hF' ?_ ?_ ?_
  · intro V hV
    rw [mul_div_cancel₀ _ hr.ne']; exact hode V hV
  · simpa using hinf
  · have e : C / r + 0 * VB + ((1 - α) * VB - C / r) = (1 - α) * VB := by ring
    rw [e]; exact hbdy

/-- Equity value (13) is the only solution of equation (3) with flow `-(1 - τ) C` that is zero
at the boundary and behaves like `V - (1 - τ) C / r` as asset value grows. -/
theorem equity_unique (τ C : ℝ) {r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB)
    {F F' F'' : ℝ → ℝ}
    (hF : ∀ V, VB < V → HasDerivAt F (F' V) V)
    (hF' : ∀ V, VB < V → HasDerivAt F' (F'' V) V)
    (hode : ∀ V, VB < V → s2 / 2 * V ^ 2 * F'' V + r * V * F' V - r * F V - (1 - τ) * C = 0)
    (hinf : Tendsto (fun V => F V - V) atTop (𝓝 (-((1 - τ) * C / r))))
    (hbdy : Tendsto F (𝓝[>] VB) (𝓝 0)) :
    ∀ V, VB < V → F V = equity r s2 τ C VB V := by
  have hf : equity r s2 τ C VB
      = gen (-((1 - τ) * C / r)) 1 ((1 - τ) * C / r - VB) VB (expo r s2) := by
    funext v; unfold equity gen; ring
  rw [hf]
  refine gen_unique hr hs hVB hF hF' ?_ ?_ ?_
  · intro V hV
    have e : r * -((1 - τ) * C / r) = -((1 - τ) * C) := by field_simp
    rw [e]; linarith [hode V hV]
  · simpa using hinf
  · have e : -((1 - τ) * C / r) + 1 * VB + ((1 - τ) * C / r - VB) = 0 := by ring
    rw [e]; exact hbdy

/-- Total firm value (12) is the only solution of equation (3) with flow `τ C` that equals
`(1 - α) VB` at the boundary and behaves like `V + τ C / r` as asset value grows. -/
theorem firmValue_unique (α τ C : ℝ) {r s2 VB : ℝ} (hr : 0 < r) (hs : 0 < s2) (hVB : 0 < VB)
    {F F' F'' : ℝ → ℝ}
    (hF : ∀ V, VB < V → HasDerivAt F (F' V) V)
    (hF' : ∀ V, VB < V → HasDerivAt F' (F'' V) V)
    (hode : ∀ V, VB < V → s2 / 2 * V ^ 2 * F'' V + r * V * F' V - r * F V + τ * C = 0)
    (hinf : Tendsto (fun V => F V - V) atTop (𝓝 (τ * C / r)))
    (hbdy : Tendsto F (𝓝[>] VB) (𝓝 ((1 - α) * VB))) :
    ∀ V, VB < V → F V = firmValue r s2 α τ C VB V := by
  have hf : firmValue r s2 α τ C VB
      = gen (τ * C / r) 1 (-(τ * C / r) - α * VB) VB (expo r s2) := by
    funext v; unfold firmValue gen; ring
  rw [hf]
  refine gen_unique hr hs hVB hF hF' ?_ ?_ ?_
  · intro V hV
    rw [mul_div_cancel₀ _ hr.ne']; exact hode V hV
  · simpa using hinf
  · have e : τ * C / r + 1 * VB + (-(τ * C / r) - α * VB) = (1 - α) * VB := by ring
    rw [e]; exact hbdy

end Leland
