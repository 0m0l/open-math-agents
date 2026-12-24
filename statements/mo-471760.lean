import Mathlib

/-!
# Smooth unipotent algebraic groups over affine space

Source: https://mathoverflow.net/questions/471760

Let a smooth morphism of complex schemes have target the affine space `𝔸ⁿ_ℂ`.
Suppose that for every point of the target, the scheme-theoretic fiber admits the
structure of a smooth unipotent algebraic group over the residue field.
Is the source isomorphic to `𝔸ⁿ⁺ᴺ_ℂ` as a scheme for some natural number `N`?

The residue fields have characteristic zero. Over such a field a smooth unipotent
algebraic group is isomorphic as a scheme to affine space, by the split
unipotent group theorem. Conversely, affine space admits the vector group law.
We therefore express the fiber condition by an isomorphism over the residue
field. No group structure over the base is assumed.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_471760

noncomputable def affineSpace (R : CommRingCat.{0}) (n : ℕ) : Scheme.{0} :=
  Spec (CommRingCat.of (MvPolynomial (Fin n) R))

noncomputable def affineProjection (R : CommRingCat.{0}) (n : ℕ) :
    affineSpace R n ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial (Fin n) R)))

theorem main :
    ∀ (n : ℕ) (G : Scheme.{0}) (f : G ⟶ affineSpace (CommRingCat.of ℂ) n),
      Smooth f →
      (∀ p : affineSpace (CommRingCat.of ℂ) n, ∃ N : ℕ,
        Nonempty (Over.mk (f.fiberToSpecResidueField p) ≅
          Over.mk (affineProjection ((affineSpace (CommRingCat.of ℂ) n).residueField p) N))) →
      ∃ N : ℕ, Nonempty (G ≅ affineSpace (CommRingCat.of ℂ) (n + N)) := by
  sorry

end OMA.S_mo_471760
