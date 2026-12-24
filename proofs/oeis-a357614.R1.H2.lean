import OMAReductions.R_oeis_a357614_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)

open OMA.S_oeis_a357614

theorem OMA.solution : OMA.R_oeis_a357614_R1.H2 := by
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
  have mem (i n : ℕ) (h : i ≤ n) : (terms i).headD 0 ∈ terms n := by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      simp [terms]
    | succ k ih =>
      rcases h.eq_or_lt with rfl|hlt
      · simp [terms]
      · rw [terms]
        exact List.mem_cons_of_mem _ (ih (by omega))
  have ne (i j : ℕ) (lt : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
    cases j with
    | zero => omega
    | succ k =>
      intro he
      exact (fresh k).2 (he ▸ mem i k (by omega) : (terms (k+1)).headD 0 ∈ terms k)
  intro i hi j hj eq
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  rw [a, if_neg (by omega : i ≠ 0), a, if_neg (by omega : j ≠ 0)] at eq
  rcases lt_trichotomy i j with h|h|h
  · exact (ne (i-1) (j-1) (by omega) eq).elim
  · exact h
  · exact (ne (j-1) (i-1) (by omega) eq.symm).elim
