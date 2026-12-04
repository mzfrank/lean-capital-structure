import LeanFin.LelandBook

/-!
# Leland (1994): optimal debt falls with asset risk and rises with the riskless rate

At the optimum, debt equals leverage times firm value: `D* = L* v*`. Optimal leverage and optimal
firm value are both positive. Both fall strictly with asset variance and both rise strictly with
the riskless rate. So optimal debt has the same two strict signs. These are the entries for
`D*` in the first two columns of Leland's Table II.
-/

namespace Leland

section
variable {r s2 α τ V : ℝ}

lemma vopt_pos (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    0 < vopt r s2 α τ V := by
  rw [vopt_eq hr hs hα hτ0 hτ1 hV]
  have hφ := phi_pos (bb_pos hα hτ0 hτ1) (expo_pos hr hs)
  have h1t : 0 < 1 - τ := by linarith
  positivity

lemma Dopt_pos (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) : 0 < Dopt r s2 α τ V := by
  rw [Dopt_proportional hr hs hα0 hτ0 hτ1 hV]
  exact mul_pos hV (Dopt_one_pos hr hs hα0 hα1 hτ0 hτ1)

lemma Dopt_eq_Lopt_mul_vopt (hr : 0 < r) (hs : 0 < s2) (hα : 0 ≤ α) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) : Dopt r s2 α τ V = Lopt r s2 α τ V * vopt r s2 α τ V := by
  unfold Lopt
  rw [div_mul_cancel₀ _ (vopt_pos hr hs hα hτ0 hτ1 hV).ne']

lemma Lopt_pos (hr : 0 < r) (hs : 0 < s2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hV : 0 < V) : 0 < Lopt r s2 α τ V :=
  div_pos (Dopt_pos hr hs hα0 hα1 hτ0 hτ1 hV) (vopt_pos hr hs hα0 hτ0 hτ1 hV)

/-- Table II: optimal debt falls when asset risk rises. -/
theorem Dopt_decreasing_in_risk {s2' : ℝ} (hr : 0 < r) (hs : 0 < s2) (hss : s2 < s2')
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Dopt r s2' α τ V < Dopt r s2 α τ V := by
  have hs' : 0 < s2' := hs.trans hss
  rw [Dopt_eq_Lopt_mul_vopt hr hs' hα0 hτ0 hτ1 hV, Dopt_eq_Lopt_mul_vopt hr hs hα0 hτ0 hτ1 hV]
  have hL := Lopt_decreasing_in_risk hr hs hss hα0 hτ0 hτ1 hV
  have hv := vopt_decreasing_in_risk hr hα0 hτ0 hτ1 hV hs hss
  have hL0 := Lopt_pos hr hs' hα0 hα1 hτ0 hτ1 hV
  have hv0 := vopt_pos hr hs' hα0 hτ0 hτ1 hV
  nlinarith [mul_pos hL0 hv0, mul_pos (sub_pos.mpr hL) hv0, mul_pos hL0 (sub_pos.mpr hv),
    mul_pos (sub_pos.mpr hL) (sub_pos.mpr hv)]

/-- Table II: optimal debt rises with the riskless rate. -/
theorem Dopt_increasing_in_rate {r' : ℝ} (hr : 0 < r) (hrr : r < r') (hs : 0 < s2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1) (hV : 0 < V) :
    Dopt r s2 α τ V < Dopt r' s2 α τ V := by
  have hr' : 0 < r' := hr.trans hrr
  rw [Dopt_eq_Lopt_mul_vopt hr hs hα0 hτ0 hτ1 hV, Dopt_eq_Lopt_mul_vopt hr' hs hα0 hτ0 hτ1 hV]
  have hL := Lopt_increasing_in_rate hr hrr hs hα0 hτ0 hτ1 hV
  have hv := vopt_increasing_in_r hs hα0 hτ0 hτ1 hV hr hrr
  have hL0 := Lopt_pos hr hs hα0 hα1 hτ0 hτ1 hV
  have hv0 := vopt_pos hr hs hα0 hτ0 hτ1 hV
  nlinarith [mul_pos hL0 hv0, mul_pos (sub_pos.mpr hL) hv0, mul_pos hL0 (sub_pos.mpr hv),
    mul_pos (sub_pos.mpr hL) (sub_pos.mpr hv)]

end
end Leland

#print axioms Leland.Dopt_decreasing_in_risk
#print axioms Leland.Dopt_increasing_in_rate
