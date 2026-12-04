import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Order.FixedPoints
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# The logical structure of Hennessy and Whited (2007)

This file does not formalize the model. It formalizes the shape of the argument.

In the paper, the firm's Bellman operator depends on two schedules chosen by the debt market: the
promised yield schedule and the default schedule. Call the pair `s`. Lemma 1 shows that for given
schedules the operator `T s` is a contraction. Propositions 1 and 2 follow: the value function
exists, is unique, and is the limit of iteration.

The schedules are then defined from the value function, by a map we call `Γ`. An equilibrium is
a pair of schedules `s` with `Γ (value at s) = s`.

Three facts are proved here.
1. Propositions 1 and 2 hold for every `s`. They are statements about all schedules.
2. They do not imply that an equilibrium exists. A two line example has a contraction for every
   `s` and no equilibrium.
3. An equilibrium does exist if the outer map `s ↦ Γ (value at s)` is monotone on a complete
   lattice of schedules. This is one sufficient condition a proof could aim for.
-/

namespace HW
open scoped NNReal
open Filter Topology

section General
variable {S V : Type*} [MetricSpace V] [CompleteSpace V] [Nonempty V]
variable (T : S → V → V) {K : ℝ≥0} (hT : ∀ s, ContractingWith K (T s))

/-- The value function for given schedules `s`. -/
noncomputable def valueOf (s : S) : V := ContractingWith.fixedPoint (T s) (hT s)

include hT in
/-- Proposition 1, in abstract form: for every pair of schedules there is exactly one value
function solving the Bellman equation. -/
theorem value_exists_unique (s : S) : ∃! v, T s v = v :=
  ⟨valueOf T hT s, (hT s).fixedPoint_isFixedPt, fun _ hy => (hT s).fixedPoint_unique hy⟩

/-- Proposition 2, in abstract form: iterating the Bellman operator from any starting point
converges to that value function. -/
theorem value_by_iteration (s : S) (v₀ : V) :
    Tendsto (fun n => (T s)^[n] v₀) atTop (𝓝 (valueOf T hT s)) :=
  (hT s).tendsto_iterate_fixedPoint v₀

/-- An equilibrium: schedules that are reproduced by the value function they induce. -/
def IsEquilibrium (Γ : V → S) (s : S) : Prop := Γ (valueOf T hT s) = s

/-- A sufficient condition. If schedules form a complete lattice and the outer map is monotone,
an equilibrium exists (Tarski's fixed point theorem). -/
theorem exists_equilibrium_of_monotone {S : Type*} [CompleteLattice S] (T : S → V → V)
    (hT : ∀ s, ContractingWith K (T s)) (Γ : V → S)
    (hmono : Monotone (fun s => Γ (valueOf T hT s))) : ∃ s, IsEquilibrium T hT Γ s :=
  ⟨OrderHom.lfp ⟨_, hmono⟩, OrderHom.map_lfp (⟨_, hmono⟩ : S →o S)⟩

end General

/-! ## The inner results do not imply that an equilibrium exists -/

section Counterexample

/-- Two possible schedules. Under `true` the value function is 1, under `false` it is 0. -/
def Tex : Bool → ℝ → ℝ := fun s _ => if s then 1 else 0

/-- Every `Tex s` is a contraction, with modulus zero. -/
theorem Tex_contracting (s : Bool) : ContractingWith 0 (Tex s) :=
  ⟨zero_lt_one, LipschitzWith.const _⟩

/-- The schedule implied by a value: `true` exactly when the value is below one half. -/
noncomputable def Γex : ℝ → Bool := fun v => decide (v < 1 / 2)

theorem valueOf_Tex (s : Bool) : valueOf Tex Tex_contracting s = if s then 1 else 0 :=
  ((Tex_contracting s).fixedPoint_unique (x := if s then 1 else 0) rfl).symm

/-- The Bellman operator is a contraction for every schedule, so the analogues of Propositions 1
and 2 hold, and yet there is no equilibrium. -/
theorem no_equilibrium : ¬ ∃ s, IsEquilibrium Tex Tex_contracting Γex s := by
  rintro ⟨s, hs⟩
  unfold IsEquilibrium at hs
  rw [valueOf_Tex] at hs
  cases s
  · simp [Γex] at hs
  · simp [Γex] at hs; norm_num at hs

end Counterexample
end HW

#print axioms HW.value_exists_unique
#print axioms HW.value_by_iteration
#print axioms HW.exists_equilibrium_of_monotone
#print axioms HW.no_equilibrium
