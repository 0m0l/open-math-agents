import OMAStatements.S_oeis_a109516
import Mathlib

open OMA.S_oeis_a109516 Finset Finset.Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a109516.main := by
  intro n
  let M := matA109516 (n + 1)
  let b m := (M^(m+1)) 0 1
  have G : ∀ m, b m = ∑ p ∈ antidiagonal m, p.1.choose p.2 * n^p.1 := by
    apply Nat.twoStepInduction
    case more =>
      intro m h g
      have e : b (m+2) = n*(b (m+1)+b m) := by
        simp [b,pow_succ,Matrix.mul_apply,Fin.sum_univ_two,M,matA109516]
        ring
      rw [e,h,g,antidiagonal_succ_succ',antidiagonal_succ']
      simp [Nat.choose_succ_succ,sum_add_distrib,add_mul,pow_succ,mul_add,mul_sum]
      ring_nf
    all_goals simp [b,sq,Matrix.mul_apply,Fin.sum_univ_two,M,matA109516,antidiagonal_succ]
  change b n = _
  rw [G,← sum_antidiagonal_swap,sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply sum_subset <;> grind
