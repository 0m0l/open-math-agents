import OMAReductions.R_oeis_a357614_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)

open OMA.S_oeis_a357614

theorem OMA.solution : OMA.R_oeis_a357614_R1.H1 := by
  have fresh (k : ℕ) : 0 < (terms (k+1)).headD 0 ∧ (terms (k+1)).headD 0 ∉ terms k := by
    let l := terms k
    let j := l.headD 0 + Nat.nth Nat.Prime k
    have hj : 1 < j := (Nat.prime_nth_prime k).one_lt.trans_le (Nat.le_add_left _ _)
    have big : l.sum + j < (l.sum + j + 1) * j :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by omega))
    have h : {x : ℕ | 0 < x ∧ x ∉ l ∧ x ≠ j ∧ 1 < Nat.gcd x j}.Nonempty := by
      refine ⟨(l.sum + j + 1) * j, by omega, fun hm => ?_, by omega, ?_⟩
      · have := List.le_sum_of_mem hm
        omega
      · rwa [Nat.gcd_eq_right (Nat.dvd_mul_left _ _)]
    exact ⟨(Nat.sInf_mem h).1, (Nat.sInf_mem h).2.1⟩
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ a n
  rw [a, if_neg (by omega : n ≠ 0)]
  cases n - 1 with
  | zero => exact le_rfl
  | succ k => exact (fresh k).1
