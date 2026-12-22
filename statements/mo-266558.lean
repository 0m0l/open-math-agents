import Mathlib

/-!
Source: https://mathoverflow.net/questions/266558

Do there exist a finite group and two classes in its fourth group cohomology
with circle coefficients, in distinct automorphism orbits, with equal
Dijkgraaf–Witten partition functions on every closed oriented four-manifold?

We use the homological form of the partition function. Since the circle is
divisible, the universal coefficient theorem identifies the cohomology classes
with circle-valued characters of the fourth integral group homology. Pullback
of classes is precomposition with the induced map on homology.

For a connected manifold, the partition function sums over homomorphisms
from its fundamental group. The summand is the character evaluated on the
image of the fundamental class in group homology. We omit the common factor
given by the reciprocal of the order of the target group. Disconnected
manifolds contribute products of their connected components.

It suffices to use finite groups H and every class in H₄(H; ℤ) as probes.
For the forward implication, Kirk and Livingston's Corollary 2.6
(https://arxiv.org/abs/math/0608103) realizes each class by a connected closed
oriented smooth four-manifold equipped with an isomorphism from its
fundamental group to H. The class is the image of the fundamental class
under the classifying map for that isomorphism.
For the reverse implication, for a connected manifold use the quotient of its
fundamental group by the intersection of the kernels of all homomorphisms to G.
This quotient is finite, since the fundamental group is finitely generated.
Every homomorphism to G factors uniquely through it. The class to test in
its fourth integral group homology is the image of the fundamental class.
-/

namespace OMA.S_mo_266558

open CategoryTheory

noncomputable abbrev H4 (G : Type) [Group G] :=
  groupHomology (Rep.trivial ℤ G ℤ) 4

noncomputable def hmap {G H : Type} [Group G] [Group H] (f : G →* H) :
    H4 G ⟶ H4 H :=
  groupHomology.map f (𝟙 (Rep.trivial ℤ G ℤ)) 4

abbrev Character (G : Type) [Group G] := Multiplicative (H4 G) →* Circle

noncomputable def homFintype (H G : Type) [Group H] [Group G] [Finite H] [Finite G] :
    Fintype (H →* G) :=
  letI : Finite (H →* G) :=
    Finite.of_injective (fun f : H →* G => (f : H → G)) DFunLike.coe_injective
  Fintype.ofFinite _

noncomputable def stateSum {H G : Type} [Group H] [Group G] [Finite H] [Finite G]
    (w : Character G) (x : H4 H) : ℂ := by
  classical
  letI := homFintype H G
  exact ∑ f : H →* G, (w (Multiplicative.ofAdd (hmap f x)) : ℂ)

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (w u : Character G),
      (∀ a : G ≃* G, ∃ x : H4 G,
        w (Multiplicative.ofAdd (hmap a.toMonoidHom x)) ≠ u (Multiplicative.ofAdd x)) ∧
      (∀ (H : Type) (_ : Group H) (_ : Finite H) (x : H4 H),
        stateSum w x = stateSum u x) := by
  sorry

end OMA.S_mo_266558
