import Mathlib

namespace OMA.S_mo_168082

open CategoryTheory

universe u v

abbrev HasCohomologicalDimension (C : Type u) [Category.{v} C] [Abelian C] (n : ℕ) :
    Prop :=
  letI := HasExt.standard C
  (∀ (F G : C) (i : ℕ), n < i → Subsingleton (Abelian.Ext F G i)) ∧
  (∃ F G : C, ∃ e : Abelian.Ext F G n, e ≠ 0)

/--
Akhil Mathew, https://mathoverflow.net/questions/168082.

The final question asks whether the category of sheaves of vector spaces over
any field on an n-dimensional manifold has cohomological dimension exactly n.
All Ext groups above degree n must vanish, and at least one pair of sheaves
must have nonzero Ext in degree n.

The opening sentence takes X to be an n-dimensional manifold. We use the
usual nonempty, Hausdorff, second-countable topological manifold without
boundary, with charts in real Euclidean n-space. Nonemptiness is implicit
in assigning X dimension n. The sentence introducing the field k and the
category Shv_k(X) gives the coefficient category of all sheaves of k-vector
spaces, with Ext taken in that abelian category. The space, field, and
module carriers use a common arbitrary universe for Mathlib's sheafification.

Controls over the two-element field: on a point we enumerated the two
endomorphisms of the one-dimensional vector space and the splittings of
all three surjections from the two-dimensional space to it. On the real
line, for a positive sequence converging to zero, we compared 32 finite
windows of its alternating profile with the two constant profiles allowed
on a connected positive interval. Every window differed from both.

Exercise 5.8 of Pierre Schapira's An Introduction to Sheaves on Grothendieck
Topologies gives a degree-two counterexample over the rationals on the real
line. Proposition 5.1.2(v) gives the flabby
dimension in positive dimensions, and Exercise 3.12 identifies flabby and
injective sheaves over a field.
https://webusers.imj-prg.fr/~pierre.schapira/LectNotes/SHV.pdf#page=125

Not stated here: the section-cohomology vanishing and the proposed upper
bound n + 1, which are background and motivation for the final question.
-/
theorem main :
    ∀ (n : ℕ) (k : Type u) [Field k] (X : Type u) [TopologicalSpace X]
      [Nonempty X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
      HasCohomologicalDimension (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of X)) n := by
  sorry

end OMA.S_mo_168082
