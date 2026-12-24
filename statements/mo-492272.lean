import Mathlib

/-!
# Descent of the Tate property under a finite faithfully flat extension

Source: https://mathoverflow.net/questions/492272
Credit: @xstreck1

The cited source is Kedlaya's 2017 Arizona Winter School notes, Exercise 1.1.6.
Convention 0.0.1 takes Huber rings to be complete and Hausdorff.
-/

namespace OMA.S_mo_492272

/-- An open ring of definition with a finitely generated ideal of definition
whose powers induce its topology. -/
def Huber (A : Type) [CommRing A] [TopologicalSpace A] : Prop :=
  ∃ (A₀ : Subring A) (I : Ideal A₀),
    IsOpen (A₀ : Set A) ∧ I.FG ∧ (inferInstance : TopologicalSpace A₀) = I.adicTopology

/-- A Huber ring is Tate if it contains a topologically nilpotent unit. -/
def HasTateUnit (A : Type) [CommRing A] [TopologicalSpace A] : Prop :=
  ∃ u : Aˣ, IsTopologicallyNilpotent (u : A)

/-- Definition 1.1.11: the topology of a finite module is the quotient of
the product topology under a surjection from a finite free module. -/
def NaturalTopology (A B : Type) [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B] [Algebra A B] : Prop :=
  ∃ (n : ℕ) (q : (Fin n → A) →ₗ[A] B), Topology.IsQuotientMap q

theorem main :
    ∀ (A B : Type) [CommRing A] [CommRing B]
      [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
      [T2Space A] [CompleteSpace A]
      [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
      [T2Space B] [CompleteSpace B] [Algebra A B],
      Huber A → Module.Finite A B → Module.FaithfullyFlat A B →
      NaturalTopology A B → Huber B → HasTateUnit B → HasTateUnit A := by
  sorry

end OMA.S_mo_492272
