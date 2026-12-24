import OMAStatements.S_mo_311178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311178.main := by
  intro k R S V W K _ _ _ _ _ _ _ _ _ _ _ _ _ i κ a ha
  refine ⟨⟨LinearMap.mk₂ k (fun w s => a (s • w)) ?_ ?_ ?_ ?_, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro w w' s
    rw [smul_add, map_add]
  · intro c w s
    rw [smul_comm s c w, map_smul]
  · intro w s s'
    rw [add_smul, map_add]
  · intro c w s
    rw [smul_assoc, map_smul]
  · intro w r s
    simp only [LinearMap.mk₂_apply]
    rw [mul_smul, ha]
  · intro w
    simp only [LinearMap.mk₂_apply, one_smul]
  · intro t w s
    simp only [LinearMap.mk₂_apply, mul_smul]
  · rintro F ⟨_, h1, h2⟩
    ext w s
    simp only [LinearMap.mk₂_apply]
    rw [← h1, h2, one_mul]
  · intro w n b c h g s
    rw [mul_smul, h, Finset.smul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm s (c g j) (b j), map_smul]
