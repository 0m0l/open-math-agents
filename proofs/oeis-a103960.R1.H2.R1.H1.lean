import OMAReductions.R_oeis_a103960_R1_H2_R1
import Mathlib

open OMA.S_oeis_a103960

theorem OMA.solution : OMA.R_oeis_a103960_R1_H2_R1.H1 := by
  intro n p hn hp hle hmod3 hsieve
  have hpn_prime : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (n - 1)
  have hpn_gt3 : 3 < prime n := by
    have h1 : Nat.nth Nat.Prime 1 = 3 := by
      have hc : Nat.count Nat.Prime 3 = 1 := by decide
      rw [← hc]; exact Nat.nth_count Nat.prime_three
    unfold prime
    rw [← h1]
    exact Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
  have hp_ge3 : 3 ≤ p := by rcases hmod3 with rfl | ⟨h, _⟩ <;> omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hpn_odd : Odd (prime n) := hpn_prime.odd_of_ne_two (by omega)
  have hmul_ge9 : 9 ≤ prime n * p :=
    Nat.mul_le_mul (le_of_lt hpn_gt3) hp_ge3
  set M := prime n * p - 2
  have hM_add : M + 2 = prime n * p := Nat.sub_add_cancel (by omega)
  by_contra hnp
  set q := M.minFac
  have hq : q.Prime := Nat.minFac_prime (by dsimp [M]; omega)
  have hqd : q ∣ M := Nat.minFac_dvd M
  have hqsq : q ^ 2 ≤ M := Nat.minFac_sq_le_self (by dsimp [M]; omega) hnp
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hqd
    have h2mul : 2 ∣ prime n * p := by
      rw [← hM_add]; exact dvd_add hqd (dvd_refl 2)
    obtain ⟨a, ha⟩ := hpn_odd
    obtain ⟨b, hb⟩ := hp_odd
    have hodd_mul : (prime n * p) % 2 = 1 := by rw [ha, hb]; ring_nf; omega
    omega
  have hq_ne3 : q ≠ 3 := by
    intro h3
    rw [h3] at hqd
    rcases hmod3 with rfl | ⟨_, heq3⟩
    · have h3_2 : 3 ∣ 2 := (Nat.dvd_add_right hqd).mp (by rw [hM_add]; exact dvd_mul_left 3 (prime n))
      omega
    · have hpn_nd3 : ¬ (3 ∣ prime n) := fun hd =>
        absurd ((hpn_prime.eq_one_or_self_of_dvd 3 hd).resolve_left (by decide)) (by omega)
      have hpn_m3 : prime n % 3 = 1 ∨ prime n % 3 = 2 := by omega
      have hM_mod3 : (prime n * p - 2) % 3 = 2 := by
        have hmul_m3 : (prime n * p) % 3 = 1 := by
          rw [Nat.mul_mod, heq3]
          rcases hpn_m3 with h | h <;> rw [h]
        omega
      dsimp [M] at hqd
      omega
  have hq_nep : q ≠ p := by
    intro hep
    rw [hep] at hqd
    have hp_2 : p ∣ 2 := (Nat.dvd_add_right hqd).mp (by rw [hM_add]; exact dvd_mul_left p (prime n))
    have : p ≤ 2 := Nat.le_of_dvd (by decide) hp_2
    omega
  have hq_nepn : q ≠ prime n := by
    intro hepn
    rw [hepn] at hqd
    have hpn_2 : prime n ∣ 2 := (Nat.dvd_add_right hqd).mp (by rw [hM_add]; exact dvd_mul_right (prime n) p)
    have : prime n ≤ 2 := Nat.le_of_dvd (by decide) hpn_2
    omega
  have hq_ge5 : 5 ≤ q := by
    have := hq.two_le
    by_contra hlt5
    rcases (by omega : q = 2 ∨ q = 3 ∨ q = 4) with h | h | h
    · exact hq_ne2 h
    · exact hq_ne3 h
    · rw [h] at hq; exact absurd hq (by decide)
  exact hsieve q hq hq_ge5 hq_nep hq_nepn hqsq hqd
