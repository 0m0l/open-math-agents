import OMAStatements.S_mo_168474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨fun j => if j.val = 0 then 1 else if j.val = 1 then -1 else 0, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  · intro i
    dsimp only
    split_ifs <;> simp
  · intro _
    simp only [one_mul]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp
