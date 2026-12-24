import OMAStatements.S_mo_111941
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_111941.main := by
  intro A _ _ _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X dX Y dY f hX hY hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      apply biprod.hom_ext'
      · apply biprod.hom_ext <;> simp [hX (n+1), hf (n+1)]
      · apply biprod.hom_ext <;> simp [hY n]
    · intro n
      apply biprod.hom_ext <;> simp
    · intro n
      simp
    · intro n
      simp [hX (n+1)]
  · intro X Y X' Y' dX dY dX' dY' f f' α β hα hβ hc
    refine ⟨?_, ?_, ?_⟩
    · intro n
      apply biprod.hom_ext'
      · apply biprod.hom_ext <;> simp [hα (n+1), hc (n+1)]
      · apply biprod.hom_ext <;> simp [hβ n]
    · intro n
      simp
    · intro n
      simp
  · intro X Y n
    apply biprod.hom_ext' <;> simp
  · intro X Y X' Y' X'' Y'' a b c d n
    apply biprod.hom_ext' <;> simp
  · intro X Y X' Y' dX dY dX' dY' f f' α β hf hf' hc hα hβ
    obtain ⟨a, ha⟩ := hα
    obtain ⟨b, hb⟩ := hβ
    simp only [sub_zero] at ha hb
    refine ⟨fun n => a n ≫ f' n - f (n+1) ≫ b n, ?_, ?_⟩
    · intro n
      have e1 : a n ≫ dX' n = α (n+1) - dX (n+1) ≫ a (n+1) := by rw [ha n]; abel
      have e2 : b n ≫ dY' n = β (n+1) - dY (n+1) ≫ b (n+1) := by rw [hb n]; abel
      have e3 : f (n+1) ≫ dY (n+1) = dX (n+1) ≫ f (n+1+1) := hf (n+1)
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.neg_comp, Category.assoc]
      rw [hf' n, reassoc_of% e1, e2]
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.assoc]
      rw [reassoc_of% e3, hc (n+1)]
      abel
    · refine ⟨fun n => biprod.map (-a (n+1)) (b n), ?_⟩
      intro n
      apply biprod.hom_ext'
      · apply biprod.hom_ext
        · simp [ha (n+1)]
        · simp
          abel
      · apply biprod.hom_ext
        · simp
        · simp [hb n]
