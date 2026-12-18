import Mathlib

/-!
# Two definitions of smoothness?

Source: https://mathoverflow.net/questions/107273
Asker: LMN
Credit: @evnsnclr

If a flat morphism between finite-type schemes over an arbitrary field has
relative differentials locally free of rank n and every fiber has dimension n,
must each source irreducible component contained in the inverse image of a
target irreducible component have dimension n greater than that target component?

The opening sentence specifies finite-type schemes over an arbitrary field,
so the two structure morphisms are locally of finite type and quasi-compact,
and f commutes with them. Definition 1 asks for f to be locally of finite type.
Definition 2 supplies flatness, local freeness of rank n, and the quantification
over all pairs of irreducible components with the indicated image inclusion.
On compatible affine opens the relative differential sheaf corresponds to the
module of Kähler differentials of the section rings, so a local trivialization
is expressed by an isomorphism of that module with n copies of the source
section ring.

LMN specifies in comment 276269 that all fibers at all points of the target
have the same finite dimension. This is the Krull dimension of each whole
scheme-theoretic fiber, with n a natural number. The dimensions in the
component formula are Krull dimensions of the subspaces.

Controls: Over R = 𝔽₂[s, r], compare the affine-plane projection with its
disjoint union with Spec R[t, z]/(t² - s) over Spec R. The second chart is
free over R[z] by the monic relation, so it is flat over R and has
one-dimensional fibers. Its differential relation over R vanishes in
characteristic two. A numerical check compared the differential ranks
(2 on each chart), the whole fiber dimension (2 in both cases), and the
component dimensions (4 for the projection and 4 and 3 for the union)
with the required dimension 2 + 2 = 4. The union fails the component formula.

Not stated here: the comparison using Milne's pointwise relative dimension,
discussed in comment 276332, and the converse from the component condition.
The theorem states the specific implication asked in comment 276269.
-/

namespace OMA.S_mo_107273

open CategoryTheory AlgebraicGeometry

universe u

/-- Zariski local freeness of the relative differential sheaf of rank n. -/
def RelativeDifferentialsLocallyFreeOfRank {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) : Prop :=
  ∀ x : X, ∃ (U : Y.Opens) (_ : IsAffineOpen U)
    (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (e : V ≤ f ⁻¹ᵁ U),
    Nonempty (CommRingCat.KaehlerDifferential (f.appLE U V e) ≃ₗ[Γ(X, V)]
      (Fin n → Γ(X, V)))

theorem main :
    ∀ (k : Type u) [Field k] {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType pX] [QuasiCompact pX] [LocallyOfFiniteType pY] [QuasiCompact pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [LocallyOfFiniteType f] [Flat f] (n : ℕ)
    (hΩ : RelativeDifferentialsLocallyFreeOfRank f n)
    (hFibers : ∀ y : Y, topologicalKrullDim (f.fiber y) = (n : WithBot ℕ∞))
    {C : Set X} {D : Set Y} (hC : C ∈ irreducibleComponents X)
    (hD : D ∈ irreducibleComponents Y) (hImage : f '' C ⊆ D),
    topologicalKrullDim C = topologicalKrullDim D + (n : WithBot ℕ∞) := by
  sorry

end OMA.S_mo_107273
