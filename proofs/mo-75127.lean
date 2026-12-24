import OMAStatements.S_mo_75127
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75127.main) := by
  intro h
  have hmem := h !![2, -1; 5, -2] !![-2, 5; -1, 2]
    (by simp [Matrix.det_fin_two]) (by simp [Matrix.det_fin_two])
    (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [OMA.S_mo_75127.smithForm, Matrix.mul_apply, Fin.sum_univ_two])
  have key : ∀ M ∈ Submonoid.closure OMA.S_mo_75127.elementary,
      ((M 1 0 : ℤ) : ZMod 5) = 0 ∧ ((M 0 0 : ℤ) : ZMod 5) ^ 2 = 1 := by
    intro M hM
    induction hM using Submonoid.closure_induction with
    | mem x hx =>
      simp only [OMA.S_mo_75127.elementary, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    | one => simp
    | mul x y _ _ hx hy =>
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨hy1, hy2⟩ := hy
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
      refine ⟨?_, ?_⟩
      · rw [hx1, hy1]; ring
      · rw [hy1, mul_zero, add_zero, mul_pow, hx2, hy2, one_mul]
  have := (key _ hmem).2
  revert this
  decide
