import Mathlib

/-!
# A divisor through a point supporting torsion
Source: https://mathoverflow.net/questions/370198

We prove the local-to-global implication for arbitrary module sheaves on a
scheme. In the question E is the higher direct image, F is its twist by L
and G is the further twist by O(D'). Choose a section of the very ample L
nonvanishing at y. Tensoring with it gives a : E ⟶ F, an isomorphism on
an affine neighbourhood U where both line bundles are trivialized. In the
second frame the canonical divisor map d is multiplication by the local
equation s. Its vanishing at y says y is outside the basic open of s.

The nonzero torsion hypothesis is essential. Take T to be the torsion
subsheaf of E with inclusion j. We use only its stalks, nonzero at y
and zero elsewhere, so any subsheaf with that support suffices. The affine description of
quasi-coherence identifies sections on principal opens with localizations.
No finite length bound or annihilation by the maximal ideal is assumed.
-/

noncomputable section
open TopCat TopologicalSpace CategoryTheory Opposite AlgebraicGeometry
namespace OMA.S_mo_370198

theorem main : ∀ (Y : Scheme) (E F G : Y.Modules) (a : E ⟶ F) (d : F ⟶ G)
    (y : Y) (hc : IsClosed ({y} : Set Y)) (U : Y.Opens) (hu : IsAffineOpen U)
    (hy : y ∈ U) (s : Γ(Y, U)) (hs : y ∉ Y.basicOpen s)
    (ha : Function.Injective (a.app U).hom)
    (frame : Γ(G, U) ≃ₗ[Γ(Y, U)] Γ(F, U))
    (hd : ∀ z : Γ(F, U), frame ((d.app U).hom z) = s • z)
    (hq : ∀ r : Γ(Y, U), ∃ e : Γ(F, Y.basicOpen r) ≃+
        LocalizedModule (Submonoid.powers r) Γ(F, U),
      ∀ z : Γ(F, U), e (F.presheaf.map (homOfLE (Y.basicOpen_le r)).op z) =
        LocalizedModule.mkLinearMap (Submonoid.powers r) Γ(F, U) z)
    (T : Y.Modules) (j : T ⟶ E) (hj : Function.Injective (j.app U).hom)
    (ht : Nontrivial (T.presheaf.stalk y))
    (hoff : ∀ p : Y, p ≠ y → Subsingleton (T.presheaf.stalk p)),
    ¬ Function.Injective (d.app ⊤).hom := by
  sorry

end OMA.S_mo_370198
