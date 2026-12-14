import OMAStatements.S_mo_478867
import Mathlib

/-!
All ten identities follow from bilinearity of composition after substituting the hypotheses;
doubling is written as a sum so that only additivity of composition is needed. For the last
part take `f = 0`, `h = id` and `g = 2 • id` on the integers.
-/

theorem OMA.solution : type_of% @OMA.S_mo_478867.main := by
  refine ⟨?_, ?_⟩
  · intro R _ A B C D _ _ _ _ _ _ _ _ f g j h h' t a b c k k' p q l hg hj hb hc hq
    refine ⟨?_, ?_, ?_, ⟨zero_add h, add_zero h⟩, add_assoc h h' t, ?_, ?_, ?_, ?_, ?_⟩
    · rw [smul_zero, add_zero]
    · subst hg hj
      abel
    · subst hg hb
      simp only [two_smul, LinearMap.add_comp, LinearMap.comp_add]
      abel
    · rw [LinearMap.zero_comp, LinearMap.comp_zero, add_zero]
    · rw [LinearMap.zero_comp, LinearMap.id_comp, zero_add]
    · rw [LinearMap.comp_id, LinearMap.comp_zero, add_zero]
    · simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
      abel
    · subst hg hc
      simp only [two_smul, LinearMap.add_comp, LinearMap.comp_add]
      abel
  · refine ⟨0, 2 • LinearMap.id, LinearMap.id, ?_, ?_, (zero_add _).symm⟩
    · intro e
      have h1 := LinearMap.congr_fun e 1
      simp at h1
    · intro e
      have h1 := LinearMap.congr_fun e 1
      simp at h1
