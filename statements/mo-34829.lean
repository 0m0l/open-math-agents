import Mathlib

/-!
# Factoring a morphism to an affine scheme over the base

Source: https://mathoverflow.net/questions/34829
Credit: @futurum-dev

The base scheme is arbitrary. The source morphism is proper over a topologically
dense subscheme, represented by the immersion `i`. The affine morphism is the
structure map `p : Y ⟶ S`. The map whose factorization is in question is `g : X ⟶ Y`.

Finite presentation includes local finite presentation, quasi-compactness and
quasi-separatedness. The geometric fiber assumptions concern the fibers of `f`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace OMA.S_mo_34829

theorem main :
    ∀ {S X Y U : Scheme.{u}} (f : X ⟶ S) (p : Y ⟶ S) (i : U ⟶ S),
      LocallyOfFinitePresentation f → QuasiCompact f → QuasiSeparated f →
      LocallyOfFinitePresentation p → QuasiCompact p → QuasiSeparated p →
      IsAffineHom p → Flat f → Surjective f → IsSeparated f →
      GeometricallyConnected f → GeometricallyReduced f →
      IsImmersion i → DenseRange i → IsProper (pullback.snd f i) →
      ∀ g : X ⟶ Y, g ≫ p = f →
        ∃ s : S ⟶ Y, s ≫ p = 𝟙 S ∧ f ≫ s = g := by
  sorry

end OMA.S_mo_34829
