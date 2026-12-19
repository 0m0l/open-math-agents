import OMAStatements.S_mo_235052
import Mathlib

open OMA.S_mo_235052 in
theorem alpha3_filter :
    (Finset.univ.filter (fun s : Fin (3 * (3 - 1) / 2) → Fin 3 × Fin 3 => IsChain s)) =
    {![(0,1),(0,2),(1,2)], ![(0,1),(1,2),(0,1)], ![(1,2),(0,1),(1,2)], ![(1,2),(0,2),(0,1)]} := by
  decide +kernel

open OMA.S_mo_235052 in
theorem alpha3_eq (A : Matrix (Fin (3 * (3 - 1) / 2)) (Fin 3) ℤ) :
    alpha 3 A =
      (A 0 0 - A 0 1) * (A 1 0 - A 1 2) * (A 2 1 - A 2 2)
      + (A 0 0 - A 0 1) * (A 1 1 - A 1 2) * (A 2 0 - A 2 1)
      + (A 0 1 - A 0 2) * (A 1 0 - A 1 1) * (A 2 1 - A 2 2)
      + (A 0 1 - A 0 2) * (A 1 0 - A 1 2) * (A 2 0 - A 2 1) := by
  unfold alpha
  rw [alpha3_filter]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [Fin.prod_univ_three]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_235052.main := by
  intro A
  constructor
  · intro k l
    rw [alpha3_eq, alpha3_eq]
    fin_cases k <;> fin_cases l <;> simp [Matrix.submatrix, Equiv.swap_apply_def] <;> ring
  · intro i j hij
    rw [alpha3_eq, alpha3_eq]
    fin_cases i <;> fin_cases j <;> simp [Matrix.submatrix, Equiv.swap_apply_def] at hij ⊢ <;> ring
