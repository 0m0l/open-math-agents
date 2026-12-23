import Mathlib

/-!
Source: https://mathoverflow.net/questions/406114
Credit: @sturdy4days

The profinite integers are the product of the p-adic integer rings, over
all rational primes. A point over a ring is a morphism from its spectrum
over Spec ℤ. The isomorphism after base change is over Spec ℤ̂.
-/

namespace OMA.S_mo_406114

open CategoryTheory AlgebraicGeometry

/-- The profinite completion of ℤ as a ring. -/
abbrev ZHat := (p : Nat.Primes) → @PadicInt p.val ⟨p.property⟩

noncomputable def completionMap : Spec (CommRingCat.of ZHat) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (Int.castRingHom ZHat))

/-- Finite type for a scheme over ℤ means that its structure morphism is
quasi-compact and locally of finite type. -/
def finiteType (X : Over (Spec (CommRingCat.of ℤ))) : Prop :=
  QuasiCompact X.hom ∧ LocallyOfFiniteType X.hom

/-- Does every finite type ℤ-scheme with a ℤ̂-point have a form in the same
ℤ̂-isomorphism class that has an integral point? -/
theorem main : ∀ X : Over (Spec (CommRingCat.of ℤ)), finiteType X →
    Nonempty (Over.mk completionMap ⟶ X) →
    ∃ Y : Over (Spec (CommRingCat.of ℤ)), finiteType Y ∧
      Nonempty ((Over.pullback completionMap).obj X ≅ (Over.pullback completionMap).obj Y) ∧
      Nonempty (Over.mk (𝟙 (Spec (CommRingCat.of ℤ))) ⟶ Y) := by
  sorry

end OMA.S_mo_406114
