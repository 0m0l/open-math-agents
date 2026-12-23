import OMAReductions.R_mo_342609_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy
-- Two distinct odd prime factors, both at least 5: sigma(u) phi(u) < u^2 while
-- phi(u)/u >= 16/25 forces (u + phi(u)) phi(u) > u^2.

namespace OMA.P_mo_342609_R1_H1_R2_H3

open ArithmeticFunction Finset

lemma geom (q : ℕ) : ∀ n : ℕ, (∑ k ∈ range n, (q + 1) ^ k) * q + 1 = (q + 1) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, add_mul, pow_succ, add_right_comm, geom q n]
    ring

lemma poly {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    (a + 1) ^ 2 * (b + 1) ^ 2 ≤ a * b * ((a + 1) * (b + 1) + a * b) := by
  have h9 : 16 * ((a + 1) * (b + 1)) ≤ 25 * (a * b) := by nlinarith
  have hs : 0 ≤ (a + 1) * (b + 1) := Nat.zero_le _
  nlinarith [Nat.mul_le_mul h9 h9, Nat.mul_le_mul_left ((a + 1) * (b + 1)) h9]

lemma two_pow {p q c d : ℕ} (hp : p.Prime) (hq : q.Prime) (h5p : 5 ≤ p) (h5q : 5 ≤ q)
    (hpq : p ≠ q) :
    sigma 1 (p ^ (c + 1) * q ^ (d + 1)) ≠
      p ^ (c + 1) * q ^ (d + 1) + (p ^ (c + 1) * q ^ (d + 1)).totient := by
  have cop : Nat.Coprime (p ^ (c + 1)) (q ^ (d + 1)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).mpr hpq)
  rw [isMultiplicative_sigma.map_mul_of_coprime cop, Nat.totient_mul cop,
    Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq,
    sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hq]
  obtain ⟨a, rfl⟩ : ∃ a, p = a + 1 := ⟨p - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have gX := geom a (c + 1 + 1)
  have gY := geom b (d + 1 + 1)
  generalize ∑ k ∈ range (c + 1 + 1), (a + 1) ^ k = X at gX ⊢
  generalize ∑ k ∈ range (d + 1 + 1), (b + 1) ^ k = Y at gY ⊢
  have hP : 0 < (a + 1) ^ c := by positivity
  have hQ : 0 < (b + 1) ^ d := by positivity
  simp only [pow_succ] at gX gY ⊢
  generalize (a + 1) ^ c = P at gX gY hP ⊢
  generalize (b + 1) ^ d = Q at gX gY hQ ⊢
  intro h
  have e1 : X * a * (Y * b) = P * Q * (a * b * ((a + 1) * (b + 1) + a * b)) := by
    rw [show X * a * (Y * b) = (X * Y) * (a * b) by ring, h]
    ring
  have e2 : (X * a + 1) * (Y * b + 1) = P * Q * ((a + 1) ^ 2 * (b + 1) ^ 2) := by
    rw [gX, gY]
    ring
  have lt : X * a * (Y * b) < (X * a + 1) * (Y * b + 1) := by nlinarith
  rw [e1, e2] at lt
  have lt2 := Nat.lt_of_mul_lt_mul_left lt
  have := poly (a := a) (b := b) (by omega) (by omega)
  omega

lemma decomp {u : ℕ} (hu : Odd u) (hc : u.primeFactors.card = 2) :
    ∃ p q c d, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p ^ (c + 1) * q ^ (d + 1) := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨p, hp⟩ : u.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  have pp := Nat.prime_of_mem_primeFactors hp
  have pd := Nat.dvd_of_mem_primeFactors hp
  obtain ⟨e, w, hw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 p pp.ne_one
  have hw0 : w ≠ 0 := by rintro rfl; simp at hu0
  have he : e ≠ 0 := by
    rintro rfl
    simp at pd
    exact hw pd
  have hpw : p ∉ w.primeFactors := fun h => hw (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (pow_ne_zero _ pp.ne_zero) hw0, Nat.primeFactors_prime_pow he pp,
    ← Finset.insert_eq, Finset.card_insert_of_notMem hpw] at hc
  have hw1 : w.primeFactors.card = 1 := by omega
  obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff w).mp
    (isPrimePow_iff_card_primeFactors_eq_one.mpr hw1)
  have hpq : p ≠ q := by
    rintro rfl
    exact hw (dvd_pow_self p (by omega))
  exact ⟨p, q, e - 1, k - 1, pp, hq, hpq, by
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]⟩

lemma five_le {p u : ℕ} (hp : p.Prime) (hu : Odd u) (h3 : ¬ 3 ∣ u) (hd : p ∣ u) : 5 ≤ p := by
  have h2 := hp.two_le
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hd)
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 hd
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
  omega

end OMA.P_mo_342609_R1_H1_R2_H3

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R2.H3 := by
  intro u hu _ hc h3
  obtain ⟨p, q, c, d, hp, hq, hpq, rfl⟩ := OMA.P_mo_342609_R1_H1_R2_H3.decomp hu hc
  have dp : p ∣ p ^ (c + 1) * q ^ (d + 1) := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) _
  have dq : q ∣ p ^ (c + 1) * q ^ (d + 1) := Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  exact OMA.P_mo_342609_R1_H1_R2_H3.two_pow hp hq
    (OMA.P_mo_342609_R1_H1_R2_H3.five_le hp hu h3 dp)
    (OMA.P_mo_342609_R1_H1_R2_H3.five_le hq hu h3 dq) hpq
