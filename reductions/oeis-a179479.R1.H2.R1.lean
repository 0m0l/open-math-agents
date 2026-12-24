import OMAReductions.R_oeis_a179479_R1
import Mathlib

/-
  Threshold split for H2 of oeis-a179479.R1 at N = 1000.
  For N ≤ 1000, q = 1009 (with consecutive primes 997, 1009, 1013) gives (1009 - 997)/(1013 - 1009) = 3, denominator 1.
  The leftover is the same statement for N > 1000.
-/

namespace OMA.R_oeis_a179479_R1_H2_R1

open OMA.S_oeis_a179479

private lemma count_prime_gap {p q : ℕ} (hp : p.Prime) (hpq : p < q)
    (hgap : ∀ m, p + 1 ≤ m → m < q → ¬ m.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have hstep : ∀ k, p + 1 ≤ k → k ≤ q → Nat.count Nat.Prime k = Nat.count Nat.Prime (p + 1) := by
    intro k hk1 hk2
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le hk1 with heq | hlt
      · rw [heq]
      · rw [Nat.count_succ, if_neg (hgap m (by omega) (by omega)), Nat.add_zero]
        exact ih (by omega) (by omega)
  rw [hstep q (by omega) le_rfl, Nat.count_succ, if_pos hp]

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 1000 → ∃ q : ℕ, N < q ∧ ok 0 q

def H2 : Prop :=
  ∀ N : ℕ, 1000 < N → ∃ q : ℕ, N < q ∧ ok 0 q

theorem H1_holds : H1 := by
  intro N hN
  refine ⟨1009, by omega, by norm_num, by omega, ?_⟩
  have h997 : (997 : ℕ).Prime := by norm_num
  have h1009 : (1009 : ℕ).Prime := by norm_num
  have h1013 : (1013 : ℕ).Prime := by norm_num
  have hc1 : Nat.count Nat.Prime 1009 = Nat.count Nat.Prime 997 + 1 :=
    count_prime_gap h997 (by omega) (by intro m hm1 hm2; interval_cases m <;> norm_num)
  have hc2 : Nat.count Nat.Prime 1013 = Nat.count Nat.Prime 1009 + 1 :=
    count_prime_gap h1009 (by omega) (by intro m hm1 hm2; interval_cases m <;> norm_num)
  have hprev : prevP 1009 = 997 := by
    unfold prevP
    rw [hc1, Nat.add_sub_cancel, Nat.nth_count h997]
  have hnext : nextP 1009 = 1013 := by
    unfold nextP
    rw [← hc2, Nat.nth_count h1013]
  rw [hprev, hnext]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a179479_R1.H2 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 1000 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_oeis_a179479_R1_H2_R1
