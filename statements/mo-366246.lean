import Mathlib

/-!
# Commutative group stacks and Galois cohomology

Source: https://mathoverflow.net/questions/366246

For a number field k and a short exact sequence of commutative group stacks A, B, C,
the question asks for a canonical cohomology sequence extending the sequence on k-points,
using the triangle A♭ ⟶ B♭ ⟶ C♭ ⟶ A♭[1] suggested in the post.

We use strictly commutative Picard stacks on the small étale site of Spec k, in their
derived-category presentation from the source discussion (Brochard, arXiv:1404.0285,
Theorem 2.5 and Proposition 2.10, applied in the étale topology). The presentations
are objects of cohomological amplitude [-1, 0]. A short exact sequence of stacks
is presented by a distinguished triangle, including its specified boundary map.

Put Hⁿ(k, X) = Hom in the derived category from the constant integer sheaf in degree
zero to X[n]. These are the hypercohomology groups of the presentation X. In degree
zero this computes isomorphism classes of k-points of the Picard stack. On a sheaf
in degree zero the definition reduces to ordinary étale sheaf cohomology.
For every short exact sequence the canonical maps give a long exact sequence
Hⁿ(k, A) ⟶ Hⁿ(k, B) ⟶ Hⁿ(k, C) ⟶ Hⁿ⁺¹(k, A) ⟶ ⋯.
The displayed initial zero in the question applies precisely when the boundary
H⁻¹(k, C) ⟶ H⁰(k, A) vanishes. It need not vanish in general.
-/

namespace OMA.S_mo_366246

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits AlgebraicGeometry

noncomputable section

abbrev baseScheme (k : Type) [Field k] : Scheme.{0} := Spec (CommRingCat.of k)

abbrev AbelianSheaves (k : Type) [Field k] :=
  Sheaf (baseScheme k).smallEtaleTopology AddCommGrpCat.{0}

local instance (k : Type) [Field k] : HasDerivedCategory (AbelianSheaves k) :=
  HasDerivedCategory.standard _

abbrev D (k : Type) [Field k] := DerivedCategory (AbelianSheaves k)

/-- The constant integer sheaf in degree zero. -/
def coefficients (k : Type) [Field k] : D k :=
  (DerivedCategory.singleFunctor (AbelianSheaves k) 0).obj
    ((constantSheaf (baseScheme k).smallEtaleTopology AddCommGrpCat).obj (AddCommGrpCat.of ℤ))

/-- Shifting this functor by n computes degree n hypercohomology. -/
abbrev hypercohomology (k : Type) [Field k] : D k ⥤ AddCommGrpCat.{1} :=
  preadditiveCoyoneda.obj (Opposite.op (coefficients k))

/-- The amplitude of a strictly commutative Picard stack. -/
def IsPicard {k : Type} [Field k] (X : D k) : Prop :=
  X.IsGE (-1) ∧ X.IsLE 0

/-- A short exact sequence in the derived presentation of Picard stacks. -/
def IsStackExtension {k : Type} [Field k] (T : Triangle (D k)) : Prop :=
  T ∈ distTriang (D k) ∧ IsPicard T.obj₁ ∧ IsPicard T.obj₂ ∧ IsPicard T.obj₃

theorem main : ∀ (k : Type) [Field k] [NumberField k],
    (∀ T : Triangle (D k), IsStackExtension T →
      (∀ n : ℤ, ((hypercohomology k).homologySequenceComposableArrows₅ T n (n + 1) rfl).Exact) ∧
      (Mono (((hypercohomology k).shift (0 : ℤ)).map T.mor₁) ↔
        (hypercohomology k).homologySequenceδ T (-1 : ℤ) 0 (by norm_num) = 0)) ∧
    (∃ T : Triangle (D k), IsStackExtension T ∧
      ¬ Mono (((hypercohomology k).shift (0 : ℤ)).map T.mor₁)) := by sorry

end

end OMA.S_mo_366246
