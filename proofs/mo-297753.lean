import OMAStatements.S_mo_297753
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_297753.main := by
  intro X Y Z f g hs hsurj hpb
  haveI := hs
  haveI := hsurj
  haveI : EffectiveEpi f := inferInstance
  have w : ∀ {W : Scheme} (g1 g2 : W ⟶ X), g1 ≫ f = g2 ≫ f → g1 ≫ g = g2 ≫ g := by
    intro W g1 g2 hg
    calc g1 ≫ g = (pullback.lift g1 g2 hg ≫ pullback.fst f f) ≫ g := by rw [pullback.lift_fst]
      _ = pullback.lift g1 g2 hg ≫ (pullback.fst f f ≫ g) := Category.assoc _ _ _
      _ = pullback.lift g1 g2 hg ≫ (pullback.snd f f ≫ g) := by rw [hpb]
      _ = g2 ≫ g := by rw [← Category.assoc, pullback.lift_snd]
  exact ⟨EffectiveEpi.desc f g w, EffectiveEpi.fac f g w,
    fun h hh => EffectiveEpi.uniq f g w h hh⟩
