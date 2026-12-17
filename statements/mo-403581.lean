import Mathlib

/-!
# A circle action with fixed points on a nonsmoothable manifold

Source: Nick L, https://mathoverflow.net/questions/403581
Credit: @alan008

The primary question asks for finitely many fixed points, at least one.
The author asks about smoothable components only if the answer is negative.
We record that alternative separately so it cannot weaken the main target.
-/

namespace OMA.S_mo_403581

open TopologicalSpace
open scoped Manifold ContDiff

/-- The topology is fixed, but both the dimension and the atlas may vary.
This tests for the existence of any compatible smooth structure. -/
def Smoothable (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (d : ℕ) (_atlas : ChartedSpace (Fin d → ℝ) X),
    IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ X

/-- A closed topological manifold is compact and without boundary.
The question imposes no connectedness or effectiveness hypothesis.
We use a left action since the circle is abelian. The condition P is
evaluated on the common fixed set with its subspace topology. -/
def HasExample (P : ∀ (F : Type) [TopologicalSpace F], Prop) : Prop :=
  ∃ (n : ℕ) (M : Type) (_top : TopologicalSpace M)
    (_charts : ChartedSpace (Fin n → ℝ) M) (_action : MulAction Circle M),
    T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧
    ¬ Smoothable M ∧ ContinuousSMul Circle M ∧
    (MulAction.fixedPoints Circle M).Nonempty ∧ P (MulAction.fixedPoints Circle M)

/-- The follow-up asks for a smooth structure on each connected
component, with no requirement that their dimensions agree. -/
def FollowUp : Prop :=
  HasExample (fun F _ =>
    ∀ x : F, Smoothable (connectedComponent x))

theorem main : HasExample (fun F _ => Finite F) := by
  sorry

end OMA.S_mo_403581
