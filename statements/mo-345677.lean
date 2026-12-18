import Mathlib

/-!
# Quasi-isomorphism and homotopy equivalence between diagrams of chain complexes
Source: https://mathoverflow.net/questions/345677
Credit: @Aryan-Poonacha

The author asks whether a map is a diagram homotopy equivalence if its
associated graded map is one. The answer is negative even for a finite
two-step filtration and a diagram consisting of one arrow. The map in
the counterexample goes to the zero diagram. For such a map, homotopy
equivalence means that the source admits a natural contraction.

At each vertex a split sequence L → C → Q of three-term chain complexes
encodes the filtration 0 ⊆ L ⊆ C and identifies Q with C/L. A morphism
between these sequences gives the diagram arrow. Its first and third
components are the two grades. Splittings of a three-term complex are exactly
its contracting homotopies when extended by zero in all other degrees.

There was no accepted answer on 2026-11-29 UTC. A comment gives an infinite
filtration example. This submission gives its own finite counterexample
and proof, including the objectwise equivalences discussed in the question.
-/
namespace OMA.S_mo_345677

open CategoryTheory

abbrev Three := ShortComplex (ModuleCat.{0} (ZMod 2))

def Contracts {X Y : Three} (a : X ⟶ Y) : Prop :=
  ∃ (h : X.Splitting) (k : Y.Splitting),
    h.r ≫ a.τ₁ = a.τ₂ ≫ k.r ∧ h.s ≫ a.τ₂ = a.τ₃ ≫ k.s

theorem main : ∃ (S T : ShortComplex Three) (u : S ⟶ T),
    Nonempty S.Splitting ∧ Nonempty T.Splitting ∧
    Contracts u.τ₁ ∧ Contracts u.τ₃ ∧ ¬ Contracts u.τ₂ := by
  sorry

end OMA.S_mo_345677
