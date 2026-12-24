import OMAStatements.S_mo_283197
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283197.main := by
  refine ⟨4, 2, .fromRel fun i j => (i.1+1)%4 = j, .fromRel fun i j => i.1+1 = j, ?_, ⟨![![1,0],![0,1],![1,0],![0,1]], ?_, ?_⟩, ?_⟩
  · intro i j
    simp
    omega
  · intro i
    fin_cases i <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · rintro ⟨v, hn, hf⟩
    have h1 := (hf 0 1 (by decide)).1 (by simp)
    have h2 := (hf 1 2 (by decide)).1 (by simp)
    have h3 := (hf 2 3 (by decide)).1 (by simp)
    have h4 := (hf 0 3 (by decide)).not.1 (by simp)
    simp [Fin.sum_univ_two, funext_iff, Fin.forall_fin_two] at *
    apply h4
    have : (v 0 0 * v 3 0 + v 0 1 * v 3 1) * (v 1 0 ^ 2 + v 1 1 ^ 2) * (v 2 0 ^ 2 + v 2 1 ^ 2) = 0 := by
      linear_combination (v 0 0 * v 2 0 + v 0 1 * v 2 1) * (v 1 0 ^ 2 + v 1 1 ^ 2) * h3 + (v 2 1 * v 3 0 - v 2 0 * v 3 1) * (v 1 0 * (v 2 1 * h1 - v 0 1 * h2) + v 1 1 * (v 0 0 * h2 - v 2 0 * h1))
    simp [add_eq_zero_iff_of_nonneg, sq_nonneg] at this
    aesop
