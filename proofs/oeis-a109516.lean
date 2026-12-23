import OMAStatements.S_oeis_a109516
import Mathlib

open OMA.S_oeis_a109516 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a109516.main := by
  intro n
  let M := matA109516 (n + 1)
  have E (m : ℕ) : (M ^ (m + 3)) 0 1 = n * (M ^ (m + 2)) 0 1 + n * (M ^ (m + 1)) 0 1 := by
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, M, matA109516]; ring
  have G : ∀ m, (M ^ (m + 1)) 0 1 = ∑ p ∈ antidiagonal m, p.1.choose p.2 * n ^ p.1 :=
    Nat.twoStepInduction (by simp [M, matA109516]) (by simp [sq, Matrix.mul_apply, Fin.sum_univ_two, M, matA109516, Nat.antidiagonal_succ]) fun m h1 h2 => by
      rw [E, h1, h2, Nat.antidiagonal_succ_succ', Nat.antidiagonal_succ']
      simp [Nat.choose_succ_succ, sum_add_distrib, add_mul, pow_succ]; simp only [mul_add, mul_sum]; ring_nf
  rw [a109516, G, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm; apply sum_subset
  · grind
  · grind
