import OMAStatements.S_mo_248806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248806.main := by
  intro wins
  refine ⟨fun k hk h => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h
    rcases Nat.eq_or_lt_of_le hk with h | h
    · subst h
      simp at h1
    · apply h2 1 h
      have hk1 : k ≠ 1 := by omega
      simp [List.count_cons, hk1]
  · rintro ⟨h1, -⟩
    simp at h1
  · refine ⟨by simp, fun b hb => ?_⟩
    interval_cases b <;> simp
