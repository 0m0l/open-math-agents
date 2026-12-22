import OMAReductions.R_oeis_a358691_R1
import Mathlib

namespace OMA.R_oeis_a358691_R1_Proof

open OMA.S_oeis_a358691

private lemma nth_prime_eq {k p : ℕ} (hp : p.Prime)
    (hc : (Finset.filter Nat.Prime (Finset.range p)).card = k) :
    Nat.nth Nat.Prime k = p := by
  have hcount : Nat.count Nat.Prime p = k := by
    rw [Nat.count_eq_card_filter_range]
    exact hc
  rw [← hcount, Nat.nth_count hp]

private lemma s_0 : s 0 = 2 := by
  simp only [s, mul_zero]
  norm_cast
  exact nth_prime_eq (by norm_num) (by decide)

private lemma s_1 : s 1 = 5 := by
  simp only [s]
  norm_cast
  exact nth_prime_eq (by norm_num) (by decide)

private lemma s_2 : s 2 = 11 := by
  simp only [s]
  norm_cast
  exact nth_prime_eq (by norm_num) (by decide)

private lemma s_3 : s 3 = 17 := by
  simp only [s]
  norm_cast
  exact nth_prime_eq (by norm_num) (by decide)

private lemma s_4 : s 4 = 23 := by
  simp only [s]
  norm_cast
  exact nth_prime_eq (by norm_num) (by decide)

end OMA.R_oeis_a358691_R1_Proof

open OMA.S_oeis_a358691 OMA.R_oeis_a358691_R1_Proof

theorem OMA.solution : OMA.R_oeis_a358691_R1.H1 := by
  intro n hn1 hn4
  interval_cases n <;> simp [g, s_0, s_1, s_2, s_3, s_4]
