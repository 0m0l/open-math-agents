import OMAStatements.S_oeis_a249241
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a249241.R1 of A249241: a(n) = p - prime(n)!/prime(n)# is prime for all n >= 1,
-- where p is the smallest prime greater than prime(n)!/prime(n)# + 1.
-- Credit: @vmancier
-- Proves that every prime q with 2*q <= m divides m! / primorial m (by elementary induction from
-- m = 2*q) and that m <= 2 * (m! / primorial m) for all m >= 4. Therefore for n >= 3, every prime
-- factor of a(n) exceeds prime(n)/2, so any prime in (x(n)+1, x(n) + (prime(n)/2 + 1)^2) forces
-- (a n).Prime. Eliminates n = 1..6 explicitly (r = 3, 3, 7, 29, 17291, 207367) and leaves
-- H1 (7 <= n <= 100) and H2 (100 < n) under the lossless window criterion.

namespace OMA.R_oeis_a249241_R1

open OMA.S_oeis_a249241

/-- Lossless window criterion for 7 <= n <= 100. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 100 →
    (¬ ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) →
    (a n).Prime

/-- Lossless window criterion for n > 100. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    (¬ ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) →
    (a n).Prime

section Helpers

private theorem primorial_succ_eq (m : ℕ) :
    primorial (m + 1) = if (m + 1).Prime then (m + 1) * primorial m else primorial m := by
  unfold primorial
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.prod_insert]
    simp [Finset.mem_filter, Finset.mem_range]
  · rfl

private theorem primorial_pos' (m : ℕ) : 0 < primorial m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [primorial_succ_eq]
    split_ifs with h
    · exact Nat.mul_pos h.pos ih
    · exact ih

private theorem primorial_dvd_fact (m : ℕ) : primorial m ∣ m.factorial := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [primorial_succ_eq, Nat.factorial_succ]
    split_ifs with h
    · exact Nat.mul_dvd_mul_left (m + 1) ih
    · exact ih.trans (dvd_mul_left _ _)

private theorem q_mul_primorial_dvd_fact {q m : ℕ} (hq : q.Prime) (hm : 2 * q ≤ m) :
    q * primorial m ∣ m.factorial := by
  induction m with
  | zero => have := hq.two_le; omega
  | succ m ih =>
    by_cases heq : m + 1 = 2 * q
    · rw [heq]
      have hnp : ¬ (2 * q).Prime := by
        intro hp
        have h2 : 2 ∣ 2 * q := dvd_mul_right 2 q
        have h2eq : 2 = 2 * q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
        have := hq.two_le
        omega
      have hstep : primorial (2 * q) = primorial (2 * q - 1) := by
        have h1 : 2 * q = (2 * q - 1) + 1 := by have := hq.two_le; omega
        conv_lhs => rw [h1, primorial_succ_eq]
        rw [if_neg (by rwa [← h1])]
      rw [hstep]
      have hfact : (2 * q).factorial = (2 * q) * (2 * q - 1).factorial := by
        have h1 : 2 * q = (2 * q - 1) + 1 := by have := hq.two_le; omega
        conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
      rw [hfact]
      have h1 : q * primorial (2 * q - 1) ∣ q * (2 * q - 1).factorial :=
        Nat.mul_dvd_mul_left q (primorial_dvd_fact (2 * q - 1))
      have h2 : q * (2 * q - 1).factorial ∣ (2 * q) * (2 * q - 1).factorial :=
        Nat.mul_dvd_mul_right (dvd_mul_left q 2) _
      exact h1.trans h2
    · have hm' : 2 * q ≤ m := by omega
      have ihm := ih hm'
      rw [primorial_succ_eq, Nat.factorial_succ]
      split_ifs with h
      · have hcomm : q * ((m + 1) * primorial m) = (m + 1) * (q * primorial m) := by ring
        rw [hcomm]
        exact Nat.mul_dvd_mul_left (m + 1) ihm
      · exact ihm.trans (dvd_mul_left _ _)

private theorem q_dvd_fact_div_primorial {q m : ℕ} (hq : q.Prime) (hm : 2 * q ≤ m) :
    q ∣ m.factorial / primorial m := by
  obtain ⟨k, hk⟩ := q_mul_primorial_dvd_fact hq hm
  refine ⟨k, ?_⟩
  rw [hk, show q * primorial m * k = primorial m * (q * k) by ring]
  exact Nat.mul_div_cancel_left (q * k) (primorial_pos' m)

private theorem le_fact_div_primorial_of_not_prime {m : ℕ} (hm : 1 ≤ m) (hnp : ¬ m.Prime) :
    m ≤ m.factorial / primorial m := by
  have h1 : m = (m - 1) + 1 := by omega
  rw [h1, primorial_succ_eq, if_neg (by rwa [← h1]), Nat.factorial_succ]
  rw [Nat.mul_div_assoc ((m - 1) + 1) (primorial_dvd_fact (m - 1))]
  have hpos : 0 < (m - 1).factorial / primorial (m - 1) :=
    Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (primorial_dvd_fact (m - 1))) (primorial_pos' _)
  calc (m - 1) + 1 = ((m - 1) + 1) * 1 := by ring
    _ ≤ ((m - 1) + 1) * ((m - 1).factorial / primorial (m - 1)) := Nat.mul_le_mul_left _ hpos

private theorem le_two_mul_fact_div_primorial {m : ℕ} (hm : 4 ≤ m) :
    m ≤ 2 * (m.factorial / primorial m) := by
  by_cases hp : m.Prime
  · have hodd : m % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    have hnp : ¬ (m - 1).Prime := by
      intro hpm
      have h2 : 2 ∣ m - 1 := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpm).mp h2
      omega
    have hcomp := le_fact_div_primorial_of_not_prime (by omega) hnp
    have h1 : m = (m - 1) + 1 := by omega
    have heq : m.factorial / primorial m = (m - 1).factorial / primorial (m - 1) := by
      rw [h1, primorial_succ_eq, if_pos (by rwa [← h1]), Nat.factorial_succ]
      exact Nat.mul_div_mul_left _ _ (by omega)
    rw [heq]
    omega
  · have := le_fact_div_primorial_of_not_prime (by omega) hp
    omega

private theorem nthPrime_eq_of_count {k p : ℕ} (hp : p.Prime)
    (hcnt : Nat.count Nat.Prime p = k - 1) : prime k = p := by
  unfold prime
  rw [← hcnt]
  exact Nat.nth_count hp

private theorem prime_1 : prime 1 = 2 := nthPrime_eq_of_count (by norm_num) (by decide)
private theorem prime_2 : prime 2 = 3 := nthPrime_eq_of_count (by norm_num) (by decide)
private theorem prime_3 : prime 3 = 5 := nthPrime_eq_of_count (by norm_num) (by decide)
private theorem prime_4 : prime 4 = 7 := nthPrime_eq_of_count (by norm_num) (by decide)
private theorem prime_5 : prime 5 = 11 := nthPrime_eq_of_count (by norm_num) (by decide)
private theorem prime_6 : prime 6 = 13 := nthPrime_eq_of_count (by norm_num) (by decide)

private theorem prime_ge_5 {n : ℕ} (hn : 3 ≤ n) : 5 ≤ prime n := by
  have hmono : prime 3 ≤ prime n := by
    unfold prime
    exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
  rw [prime_3] at hmono
  exact hmono

private theorem exists_prime_gt_x (n : ℕ) : ∃ p : ℕ, p.Prime ∧ x n + 1 < p := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (x n + 2)
  exact ⟨p, hp, by omega⟩

private theorem prime_a_of_exists_prime_in_window {n : ℕ} (hn : 3 ≤ n)
    (hw : ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) :
    (a n).Prime := by
  obtain ⟨p, hp, hpx, hpb⟩ := hw
  set S : Set ℕ := {q : ℕ | q.Prime ∧ x n + 1 < q}
  have hne : S.Nonempty := ⟨p, hp, hpx⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hr_prime : (sInf S).Prime := hmem.1
  have hr_gt : x n + 1 < sInf S := hmem.2
  have hr_le : sInf S ≤ p := Nat.sInf_le ⟨hp, hpx⟩
  have ha_eq : a n = sInf S - x n := rfl
  have ha_ge2 : 2 ≤ a n := by omega
  have ha_lt : a n < (prime n / 2 + 1) ^ 2 := by omega
  by_contra hnp
  set q := (a n).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd_a : q ∣ a n := Nat.minFac_dvd (a n)
  have hq_sq : q ^ 2 ≤ a n := Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt : q < prime n / 2 + 1 := by
    by_contra hge
    have hle : prime n / 2 + 1 ≤ q := Nat.le_of_not_lt hge
    have hpow : (prime n / 2 + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hq_le : 2 * q ≤ prime n := by omega
  have hq_dvd_x : q ∣ x n := q_dvd_fact_div_primorial hq_prime hq_le
  have hq_dvd_r : q ∣ sInf S := by
    have hsum : x n + a n = sInf S := by omega
    rw [← hsum]
    exact dvd_add hq_dvd_x hq_dvd_a
  have hqr : q = sInf S := (Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp hq_dvd_r
  have hbound : prime n ≤ 2 * x n := le_two_mul_fact_div_primorial (by have := prime_ge_5 hn; omega)
  omega

private theorem primorial_val_2 : primorial 2 = 2 := by
  decide

private theorem primorial_val_3 : primorial 3 = 6 := by
  decide

private theorem primorial_val_5 : primorial 5 = 30 := by
  have h4 : primorial 4 = 6 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, primorial_succ_eq, primorial_val_3]
    norm_num
  rw [show (5 : ℕ) = 4 + 1 by rfl, primorial_succ_eq, h4]
  norm_num

private theorem primorial_val_7 : primorial 7 = 210 := by
  have h6 : primorial 6 = 30 := by
    rw [show (6 : ℕ) = 5 + 1 by rfl, primorial_succ_eq, primorial_val_5]
    norm_num
  rw [show (7 : ℕ) = 6 + 1 by rfl, primorial_succ_eq, h6]
  norm_num

private theorem primorial_val_11 : primorial 11 = 2310 := by
  have h8 : primorial 8 = 210 := by
    rw [show (8 : ℕ) = 7 + 1 by rfl, primorial_succ_eq, primorial_val_7]
    norm_num
  have h9 : primorial 9 = 210 := by
    rw [show (9 : ℕ) = 8 + 1 by rfl, primorial_succ_eq, h8]
    norm_num
  have h10 : primorial 10 = 210 := by
    rw [show (10 : ℕ) = 9 + 1 by rfl, primorial_succ_eq, h9]
    norm_num
  rw [show (11 : ℕ) = 10 + 1 by rfl, primorial_succ_eq, h10]
  norm_num

private theorem primorial_val_13 : primorial 13 = 30030 := by
  have h12 : primorial 12 = 2310 := by
    rw [show (12 : ℕ) = 11 + 1 by rfl, primorial_succ_eq, primorial_val_11]
    norm_num
  rw [show (13 : ℕ) = 12 + 1 by rfl, primorial_succ_eq, h12]
  norm_num

private theorem x_1 : x 1 = 1 := by
  unfold x; rw [prime_1, primorial_val_2]; norm_num

private theorem x_2 : x 2 = 1 := by
  unfold x; rw [prime_2, primorial_val_3]; norm_num

private theorem x_3 : x 3 = 4 := by
  unfold x; rw [prime_3, primorial_val_5]; norm_num

private theorem x_4 : x 4 = 24 := by
  unfold x; rw [prime_4, primorial_val_7]; norm_num

private theorem x_5 : x 5 = 17280 := by
  unfold x; rw [prime_5, primorial_val_11]; norm_num

private theorem x_6 : x 6 = 207360 := by
  unfold x; rw [prime_6, primorial_val_13]; norm_num

private theorem a_eq_two_of_x_eq_one {n : ℕ} (hx : x n = 1) : (a n).Prime := by
  have hmem : 3 ∈ {p : ℕ | p.Prime ∧ x n + 1 < p} := ⟨by norm_num, by omega⟩
  have hle : sInf {p : ℕ | p.Prime ∧ x n + 1 < p} ≤ 3 := Nat.sInf_le hmem
  have hgt : x n + 1 < sInf {p : ℕ | p.Prime ∧ x n + 1 < p} := (Nat.sInf_mem ⟨3, hmem⟩).2
  have ha : a n = 2 := by unfold a; omega
  rw [ha]
  norm_num

private theorem small_cases (n : ℕ) (h1 : 1 ≤ n) (h6 : n ≤ 6) : (a n).Prime := by
  interval_cases n
  · exact a_eq_two_of_x_eq_one x_1
  · exact a_eq_two_of_x_eq_one x_2
  · exact prime_a_of_exists_prime_in_window (by norm_num) ⟨7, by norm_num, by rw [x_3]; norm_num, by rw [x_3, prime_3]; norm_num⟩
  · exact prime_a_of_exists_prime_in_window (by norm_num) ⟨29, by norm_num, by rw [x_4]; norm_num, by rw [x_4, prime_4]; norm_num⟩
  · exact prime_a_of_exists_prime_in_window (by norm_num) ⟨17291, by norm_num, by rw [x_5]; norm_num, by rw [x_5, prime_5]; norm_num⟩
  · exact prime_a_of_exists_prime_in_window (by norm_num) ⟨207367, by norm_num, by rw [x_6]; norm_num, by rw [x_6, prime_6]; norm_num⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a249241.main := by
  intro h1 h2 n hn
  by_cases h6 : n ≤ 6
  · exact small_cases n hn h6
  by_cases hw : ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2
  · exact prime_a_of_exists_prime_in_window (by omega) hw
  by_cases h100 : n ≤ 100
  · exact h1 n (by omega) h100 hw
  · exact h2 n (by omega) hw

end OMA.R_oeis_a249241_R1
