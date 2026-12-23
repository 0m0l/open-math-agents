import Mathlib
/-! # fields are K(π,1)
Source: MathOverflow question 133978
For every field K, the spectrum of K is an étale K(π,1) in the cohomological sense.
Every positive-degree étale cohomology class with finite locally constant abelian
coefficients restricts to zero on some finite étale surjective cover.
Finite local constancy is expressed by representability of the underlying presheaf
of sets by a finite étale scheme over the spectrum. -/
namespace OMA.S_mo_133978

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

theorem main : ∀ (K : Type u) [Field K],
    let X : Scheme.{u} := AlgebraicGeometry.Spec (CommRingCat.of K)
    let T : X.Etale := terminal X.Etale
    ∀ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}),
      (∃ V : X.Etale, AlgebraicGeometry.IsFinite V.hom ∧
        Nonempty ((F.obj ⋙ CategoryTheory.forget AddCommGrpCat.{u}) ≅ yoneda.obj V)) →
      ∀ (n : ℕ), 0 < n →
        let P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} := Sheaf.cohomologyPresheaf F n
        ∀ a : ↥(P.obj (Opposite.op T)),
          ∃ U : X.Etale, AlgebraicGeometry.IsFinite U.hom ∧
            AlgebraicGeometry.Surjective U.hom ∧
            (P.map (Quiver.Hom.op (terminal.from U))) a = 0 := by
  sorry

end OMA.S_mo_133978