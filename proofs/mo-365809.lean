import OMAStatements.S_mo_365809
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365809.main := by
  refine ⟨fun A B _ _ f b => ?_, fun R A B _ _ _ _ _ f b => ?_⟩
  · refine ⟨Monoid.Coprod.lift f (zpowersHom B b), ⟨?_, ?_⟩, ?_⟩
    · ext x; simp
    · simp
    · rintro g ⟨h1, h2⟩
      apply Monoid.Coprod.hom_ext
      · rw [h1]; ext x; simp
      · apply MonoidHom.ext_mint
        simp [h2]
  · refine ⟨f.coprod (LinearMap.toSpanSingleton R B b), ⟨?_, ?_⟩, ?_⟩
    · ext x; simp
    · simp
    · rintro g ⟨h1, h2⟩
      apply LinearMap.prod_ext
      · rw [h1]; ext x; simp
      · ext; simp [h2]
