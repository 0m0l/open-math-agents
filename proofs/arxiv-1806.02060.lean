import OMAStatements.S_arxiv_1806_02060
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1806_02060.main := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro j
    rcases j with _ | _ | j <;> simp [OMA.S_arxiv_1806_02060.rising, coeff_X, coeff_C, coeff_one]
  | succ n hn ih =>
    intro j
    have e : 2 ^ (n + 1 - 1) * (n + 1).factorial = 2 * (n + 1) * (2 ^ (n - 1) * n.factorial) := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
      ring
    rw [e, OMA.S_arxiv_1806_02060.rising, mul_add, coeff_add, coeff_mul_C]
    rcases j with _ | k
    · rw [coeff_mul_X_zero]
      have := ih 0
      nlinarith
    · rw [coeff_mul_X]
      have h1 := ih k
      have h2 := ih (k + 1)
      nlinarith
