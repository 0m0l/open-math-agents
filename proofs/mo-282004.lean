import OMAStatements.S_mo_282004
import Mathlib
open CategoryTheory CategoryTheory.Triangulated
theorem OMA.solution : type_of% @OMA.S_mo_282004.main := by
  intro C _ _ _ _ _ _ t
  constructor
  · intro n X Y k
    constructor
    · intro h
      have hh : t.IsLE X (-n) := ⟨h⟩
      have hs : t.IsLE (X⟦(k : ℤ)⟧) (-n - k) := ⟨t.le_shift _ _ _ (by omega) X h⟩
      have ht := t.isLE_of_le (X⟦(k : ℤ)⟧) (-n-k) (-n) (by omega)
      have ht' : t.IsLE (X⟦(k : ℤ)⟧) (1-n-1) := by convert ht using 1 <;> omega
      constructor
      · intro f g eq
        apply t.to_truncLT_obj_ext (n := 1-n) <;> assumption
      · intro f
        first | exact ⟨t.liftTruncLT f (-n) (1-n) (by omega), by simp⟩ | exact ⟨t.liftTruncLT f (1-n) (-n) (by omega), by simp⟩
    · intro h
      have hh : t.IsGE Y (-n) := ⟨h⟩
      have hs : t.IsGE (Y⟦-(k : ℤ)⟧) (-n + k) := ⟨t.ge_shift _ _ _ (by omega) Y h⟩
      have ht := t.isGE_of_ge (Y⟦-(k : ℤ)⟧) (-n) (-n+k) (by omega)
      constructor
      · intro f g eq
        apply t.from_truncGE_obj_ext <;> assumption
      · intro f
        exact ⟨t.descTruncGE f (-n), by simp⟩
  · intro A hl hg hn
    constructor
    · intro s
      obtain ⟨f,hf⟩ := s (𝟙 _)
      haveI : t.IsGE (A⟦(-1 : ℤ)⟧) 1 := ⟨t.ge_shift _ _ _ (by decide) A hg⟩
      haveI : t.IsLE ((t.truncLT 1).obj (A⟦(-1 : ℤ)⟧)) (1-1) := inferInstance
      haveI : t.IsLE ((t.truncLT 1).obj (A⟦(-1 : ℤ)⟧)) 0 := by convert this using 1 <;> decide
      haveI : t.IsGE ((𝟭 C).obj (A⟦(-1 : ℤ)⟧)) 1 := by assumption
      have hz := t.zero ((t.truncLTι 1).app (A⟦(-1 : ℤ)⟧)) 0 1 (by decide)
      simp [hz] at hf
      apply hn
      apply (Limits.IsZero.iff_id_eq_zero _).2
      apply (shiftFunctor C (-1 : ℤ)).map_injective
      change (shiftFunctor C (-1 : ℤ)).map (𝟙 A) = (shiftFunctor C (-1 : ℤ)).map 0
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]
      exact hf.symm
    · intro s
      obtain ⟨f,hf⟩ := s (𝟙 _)
      haveI : t.IsLE (A⟦(1 : ℤ)⟧) (-1) := ⟨t.le_shift _ _ _ (by decide) A hl⟩
      haveI : t.IsLE ((𝟭 C).obj (A⟦(1 : ℤ)⟧)) (-1) := by assumption
      have hz := t.zero ((t.truncGEπ 0).app (A⟦(1 : ℤ)⟧)) (-1) 0 (by decide)
      simp [hz] at hf
      apply hn
      apply (Limits.IsZero.iff_id_eq_zero _).2
      apply (shiftFunctor C (1 : ℤ)).map_injective
      change (shiftFunctor C (1 : ℤ)).map (𝟙 A) = (shiftFunctor C (1 : ℤ)).map 0
      rw [CategoryTheory.Functor.map_id, Functor.map_zero]
      exact hf.symm
