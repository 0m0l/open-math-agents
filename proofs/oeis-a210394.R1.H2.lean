import OMAReductions.R_oeis_a210394_R1

open OMA.S_oeis_a210394 OMA.R_oeis_a210394_R1

namespace A210394H2

/-- Bertrand's postulate: the next prime is at most twice the previous one. -/
theorem nth_succ_le (k : ℕ) : Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) hp.ne_zero
  have hq' : Nat.nth Nat.Prime (k + 1) ≤ q := by
    by_contra h
    have := Nat.le_nth_of_lt_nth_succ (not_le.mp h) hq
    omega
  omega

theorem S_succ (k : ℕ) : S (k + 1) = S k + Nat.nth Nat.Prime k := by
  simp only [S, Finset.sum_range_succ]

/-- From the fourth prime on, a prime is at most the sum of all smaller primes. -/
theorem nth_le_S (k : ℕ) (hk : 3 ≤ k) : Nat.nth Nat.Prime k ≤ S k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : Nat.nth Nat.Prime 3 ≤ 2 * Nat.nth Nat.Prime 2 := nth_succ_le 2
    rw [Nat.nth_prime_two_eq_five] at h
    rw [S_three]
    omega
  | succ k _ ih =>
    have h := nth_succ_le k
    rw [S_succ]
    omega

/-- Two distinct positive numbers up to `A` have product dividing `A!`. -/
theorem mul_dvd_factorial {a b A : ℕ} (ha : 0 < a) (hab : a < b) (hbA : b ≤ A) :
    a * b ∣ A.factorial := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have h1 : a ∣ c.factorial := Nat.dvd_factorial ha (by omega)
  have h2 : a * (c + 1) ∣ (c + 1).factorial := by
    rw [Nat.factorial_succ, mul_comm (c + 1)]
    exact Nat.mul_dvd_mul h1 dvd_rfl
  exact h2.trans (Nat.factorial_dvd_factorial hbA)

/-- A composite number `m ≤ 2 A` divides `A!` once `A ≥ 10`. -/
theorem composite_dvd {A m : ℕ} (hA : 10 ≤ A) (hm : 2 ≤ m) (hmA : m ≤ 2 * A)
    (hnp : ¬ m.Prime) : m ∣ A.factorial := by
  have ha2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨b, hb⟩ := Nat.minFac_dvd m
  set a := m.minFac with ha
  have hab : a ≤ b := by
    by_contra h
    have h' : b + 1 ≤ a := by omega
    have := Nat.mul_le_mul_left a h'
    nlinarith
  have hbA : b ≤ A := by
    have := Nat.mul_le_mul_right b ha2
    nlinarith
  rcases Nat.lt_or_ge a b with hlt | hge
  · rw [hb]
    exact mul_dvd_factorial (by omega) hlt hbA
  · have hba : b = a := le_antisymm hge hab
    rw [hba] at hb
    have h2a : 2 * a ≤ A := by
      by_contra h
      have h' : A + 1 ≤ 2 * a := by omega
      have := Nat.mul_le_mul h' h'
      have := Nat.mul_le_mul_right A hA
      nlinarith
    have hd : a * (2 * a) ∣ A.factorial := mul_dvd_factorial (by omega) (by omega) h2a
    rw [hb]
    exact (Dvd.intro 2 (by ring)).trans hd

end A210394H2

theorem OMA.solution : OMA.R_oeis_a210394_R1.H2 := by
  intro n m hn hlow hup hnp
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hlow ⊢
  rw [A210394H2.S_succ] at hup
  have hpA := A210394H2.nth_le_S k (by omega)
  have hA10 : 10 ≤ S k := by
    rw [← S_three]
    exact S_mono (by omega)
  exact A210394H2.composite_dvd hA10 (by omega) (by omega) hnp
