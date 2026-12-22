import OMAStatements.S_mo_474584
import Mathlib
-- Credit: @pankajarm

open scoped TensorProduct

theorem OMA.cube_ne_two_474584 (r : Cardinal.{0}) : r * r * r ≠ 2 := by
  intro h
  rcases lt_or_ge r Cardinal.aleph0 with hr | hr
  · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hr
    have h2 : n * n * n = 2 := by exact_mod_cast h
    rcases n with _ | _ | n
    · simp at h2
    · simp at h2
    · nlinarith
  · have h1 : r * r = r := Cardinal.mul_eq_self hr
    rw [h1, h1] at h
    rw [h] at hr
    exact absurd hr (not_le.mpr (by simp))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_474584.main) := by
  rintro ⟨V, _, _, ⟨e⟩⟩
  have h1 := e.rank_eq
  rw [rank_tensorProduct', rank_tensorProduct', rank_prod', Module.rank_self] at h1
  apply OMA.cube_ne_two_474584 (Module.rank ℚ V)
  rw [h1]; norm_num
