import Mathlib

/-!
# Descent of finite étale covers of a curve

Source: https://mathoverflow.net/questions/43230 (James D. Taylor).
Credit: @deepqntm

Let `K ⊆ L` be algebraically closed fields of characteristic zero and let
`C` be an integral separated curve of finite type over `K`. The question asks
whether every finite étale cover of `C_L` is isomorphic over `C_L` to the base
change of a finite étale cover of `C`.
-/

namespace OMA.S_mo_43230

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

theorem main :
    ∀ (K L : Type u) [Field K] [Field L] [CharZero K] [CharZero L]
      [IsAlgClosed K] [IsAlgClosed L] [Algebra K L]
      (C : Scheme.{u}) (f : C ⟶ Spec (CommRingCat.of K)),
      AlgebraicGeometry.IsIntegral C → IsSeparated f →
      QuasiCompact f → LocallyOfFiniteType f → topologicalKrullDim C = 1 →
      let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
      let π : pullback f b ⟶ C := pullback.fst f b
      ∀ (V : Scheme.{u}) (h : V ⟶ pullback f b), IsFinite h → Etale h →
        ∃ (Y : Scheme.{u}) (g : Y ⟶ C),
          IsFinite g ∧ Etale g ∧ ∃ e : V ≅ pullback g π, e.hom ≫ pullback.snd g π = h := by
  sorry

end OMA.S_mo_43230
