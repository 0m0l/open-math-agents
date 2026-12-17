import OMAStatements.S_mo_446351
import Mathlib

open CategoryTheory CategoryTheory.CartesianMonoidalCategory Topology CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_446351.main := by
  intro S
  let _ := Over.cartesianMonoidalCategory S
  intro G X _ _
  set a := (ModObj.smul (M := G) (X := X)).left with ha
  set p := (snd G X).left with hp
  have w : a ≫ X.hom = p ≫ X.hom := by
    rw [ha, hp, Over.w, Over.w]
    rfl
  let Q : Over S := Over.mk (coequalizer.desc X.hom w)
  let q : X ⟶ Q := Over.homMk (coequalizer.π a p) (by simp [Q])
  refine ⟨Q, q, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [isCoinducing_iff]
      intro U
      exact (TopCat.coequalizer_isOpen_iff (f := a) (g := p) U).symm
    · exact (TopCat.epi_iff_surjective (coequalizer.π a p)).1 inferInstance
  · apply Over.OverMorphism.ext
    simp only [Over.comp_left, q, Over.homMk_left]
    exact coequalizer.condition a p
  · intro Y f hf
    have hf' : a ≫ f.left = p ≫ f.left := by
      have := congrArg CommaMorphism.left hf
      simpa [ha, hp] using this
    let d : Q ⟶ Y := Over.homMk (coequalizer.desc f.left hf') (by
      apply coequalizer.hom_ext
      simp [Q])
    refine ⟨d, ?_, ?_⟩
    · apply Over.OverMorphism.ext
      simp [d, q]
    · intro d' hd'
      apply Over.OverMorphism.ext
      apply coequalizer.hom_ext
      have := congrArg CommaMorphism.left hd'
      simp only [Over.comp_left, q, Over.homMk_left] at this
      simp only [d, Over.homMk_left, coequalizer.π_desc]
      exact this
