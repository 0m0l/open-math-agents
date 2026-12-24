import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step
-- mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @bigdegenenergy
-- The step is the 27 | u leaf of the mod 27 split.
-- Proved here. The mod 8 hypothesis at p = 3 (3 % 8 = 3) and the square condition give
-- v3(u) = 0 mod 4, so v3(u) = 4 or v3(u) >= 8. Then sigma(3^v3(u)) >= 121 * 3^(v3(u) - 4).
-- Window: if 11 or 13 divides u, then sigma(u) > u + phi(u), because
-- 121 * 133 = 16093 > 81 * 121 + 54 * 110 = 15741 and 121 * 183 = 22143 > 81 * 169 + 54 * 156 = 22113.
-- If v3(u) = 4, then sigma(81) = 121 divides sigma(u) = u + phi(u). As 11 does not divide u,
-- no prime factor of u is 1 mod 11 (else 11 | phi(u), then 11 | u).
-- Left: v3(u) = 4, 11 and 13 do not divide u, no prime factor 1 mod 11 (H1);
-- v3(u) >= 8, 11 and 13 do not divide u (H2).

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

/-- v3(u) = 4, 11 and 13 do not divide u, no prime factor 1 mod 11. -/
def H1 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  (∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))) →
  27 ∣ u → ¬ 11 ∣ u → ¬ 13 ∣ u → u.factorization 3 = 4 →
  (∀ p ∈ u.primeFactors, p % 11 ≠ 1) →
  sigma 1 u ≠ u + u.totient

/-- v3(u) >= 8, 11 and 13 do not divide u. -/
def H2 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
  ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
  (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
  ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
    (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
  (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
    u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
  (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
  (∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
    (p % 4 = 1 ∧ u.factorization p % 8 = 4))) →
  27 ∣ u → ¬ 11 ∣ u → ¬ 13 ∣ u → 8 ≤ u.factorization 3 →
  sigma 1 u ≠ u + u.totient

lemma fact_ev {u p : ℕ} (hsq : IsSquare u) : Even (u.factorization p) := by
  obtain ⟨k, rfl⟩ := hsq
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    simp
  rw [Nat.factorization_mul h.ne' h.ne']
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact ⟨_, rfl⟩

lemma sq_dv {u p : ℕ} (hp : p.Prime) (hs : IsSquare u) (hd : p ∣ u) : p * p ∣ u := by
  obtain ⟨k, rfl⟩ := hs
  have hpk : p ∣ k := by
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h <;> exact h
  exact Nat.mul_dvd_mul hpk hpk

lemma le_sg {w : ℕ} (hw : w ≠ 0) : w ≤ sigma 1 w := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self w hw)

lemma sig_low {p : ℕ} (hp : p.Prime) (c k : ℕ) :
    p ^ c * (∑ j ∈ range (k + 1), p ^ j) ≤ sigma 1 (p ^ (c + k)) := by
  rw [sigma_one_apply_prime_pow hp, show c + k + 1 = c + (k + 1) by omega,
    Finset.sum_range_add (fun j => p ^ j) c (k + 1), Finset.mul_sum]
  simp only [pow_add]
  exact Nat.le_add_left _ _

lemma split_pow {u p m : ℕ} (hp : p.Prime) (hu : u ≠ 0) (hd : p ^ m ∣ u) :
    ∃ c w, ¬ p ∣ w ∧ u = p ^ (c + m) * w := by
  obtain ⟨e, w, hw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu p hp.ne_one
  have cop : Nat.Coprime (p ^ m) w :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hw).pow_left _
  have h1 : p ^ m ∣ p ^ e := cop.dvd_of_dvd_mul_right hd
  have h2 : m ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
  exact ⟨e - m, w, hw, by rw [Nat.sub_add_cancel h2]⟩

lemma close (p A B w t S : ℕ) (hp : p = 11 ∨ p = 13) (hpos : 0 < A * B * w) (ht : t ≤ w)
    (hl : A * 121 * (B * (1 + p + p ^ 2)) * w ≤ S)
    (he : S = A * 81 * (B * (p * p) * w) + A * 27 * 2 * (B * p * (p - 1) * t)) : False := by
  have ht' : A * B * t ≤ A * B * w := Nat.mul_le_mul_left _ ht
  rcases hp with rfl | rfl
  · have e1 : A * 121 * (B * (1 + 11 + 11 ^ 2)) * w = 16093 * (A * B * w) := by ring
    have e2 : A * 81 * (B * (11 * 11) * w) + A * 27 * 2 * (B * 11 * (11 - 1) * t) =
        9801 * (A * B * w) + 5940 * (A * B * t) := by norm_num; ring
    linarith
  · have e1 : A * 121 * (B * (1 + 13 + 13 ^ 2)) * w = 22143 * (A * B * w) := by ring
    have e2 : A * 81 * (B * (13 * 13) * w) + A * 27 * 2 * (B * 13 * (13 - 1) * t) =
        13689 * (A * B * w) + 8424 * (A * B * t) := by norm_num; ring
    linarith

lemma window {u p : ℕ} (hu : u ≠ 0) (hp : p = 11 ∨ p = 13) (h81 : 3 ^ 4 ∣ u)
    (hpp : p ^ 2 ∣ u) : sigma 1 u ≠ u + u.totient := by
  have hpr : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have hp3 : ¬ 3 ∣ p ^ 2 := by rcases hp with rfl | rfl <;> norm_num
  obtain ⟨c, v, hv, rfl⟩ := split_pow Nat.prime_three hu h81
  have hv0 : v ≠ 0 := by rintro rfl; simp at hu
  have hpv : p ^ 2 ∣ v := by
    have cop : Nat.Coprime (p ^ 2) (3 ^ (c + 4)) :=
      Nat.Coprime.pow_right _
        (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hp3))
    exact cop.dvd_of_dvd_mul_left hpp
  obtain ⟨d, w, hw, rfl⟩ := split_pow hpr hv0 hpv
  have hw0 : w ≠ 0 := by rintro rfl; simp at hv0
  have c3 : Nat.Coprime (3 ^ (c + 4)) (p ^ (d + 2) * w) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hv).pow_left _
  have cpw : Nat.Coprime (p ^ (d + 2)) w :=
    ((Nat.Prime.coprime_iff_not_dvd hpr).mpr hw).pow_left _
  rw [isMultiplicative_sigma.map_mul_of_coprime c3, isMultiplicative_sigma.map_mul_of_coprime cpw,
    Nat.totient_mul c3, Nat.totient_mul cpw, Nat.totient_prime_pow Nat.prime_three (by omega),
    Nat.totient_prime_pow hpr (by omega)]
  have s3 := sig_low Nat.prime_three c 4
  have sp := sig_low hpr d 2
  have e3 : ∑ j ∈ range (4 + 1), 3 ^ j = 121 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have ep : ∑ j ∈ range (2 + 1), p ^ j = 1 + p + p ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  rw [e3] at s3
  rw [ep] at sp
  have sw := le_sg hw0
  have tw := Nat.totient_le w
  have lower := Nat.mul_le_mul (Nat.mul_le_mul s3 sp) sw
  have pos : 0 < 3 ^ c * p ^ d * w := by
    have := hpr.pos
    positivity
  generalize sigma 1 (3 ^ (c + 4)) = S3 at lower ⊢
  generalize sigma 1 (p ^ (d + 2)) = Sp at lower ⊢
  generalize sigma 1 w = Sw at lower ⊢
  intro h
  have r1 : c + 4 - 1 = c + 3 := by omega
  have r2 : d + 2 - 1 = d + 1 := by omega
  rw [r1, r2] at h
  have q1 : (3 : ℕ) ^ (c + 4) = 3 ^ c * 81 := by rw [pow_add]; norm_num
  have q2 : (3 : ℕ) ^ (c + 3) = 3 ^ c * 27 := by rw [pow_add]; norm_num
  have q3 : p ^ (d + 2) = p ^ d * (p * p) := by rw [pow_add]; ring
  have q4 : p ^ (d + 1) = p ^ d * p := by rw [pow_add, pow_one]
  rw [q1, q2, q3, q4] at h
  apply close p (3 ^ c) (p ^ d) w w.totient (S3 * Sp * Sw) hp pos tw lower
  rw [mul_assoc, h, show (3 : ℕ) - 1 = 2 by norm_num]

lemma sig81 {u : ℕ} (hu : u ≠ 0) (h4 : u.factorization 3 = 4) : 121 ∣ sigma 1 u := by
  have h3 : 3 ∣ u := by
    have := Nat.ordProj_dvd u 3
    rw [h4] at this
    exact dvd_trans (dvd_pow_self 3 (by norm_num)) this
  have hmem : 3 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hu⟩
  rw [OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.sig_prod hu]
  have h := Finset.dvd_prod_of_mem (fun p => sigma 1 (p ^ u.factorization p)) hmem
  have e : sigma 1 (3 ^ u.factorization 3) = 121 := by
    rw [h4, sigma_one_apply_prime_pow Nat.prime_three]
    decide
  rw [e] at h
  exact h

lemma no_one_mod11 {u : ℕ} (hu : u ≠ 0) (h4 : u.factorization 3 = 4)
    (h11 : ¬ 11 ∣ u) (heq : sigma 1 u = u + u.totient) :
    ∀ p ∈ u.primeFactors, p % 11 ≠ 1 := by
  intro p hp hp1
  have hpr := Nat.prime_of_mem_primeFactors hp
  have ht := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
  rw [Nat.totient_prime hpr] at ht
  have h11p : 11 ∣ p - 1 := Nat.dvd_of_mod_eq_zero (by have := hpr.two_le; omega)
  have h11t : 11 ∣ u.totient := dvd_trans h11p ht
  have hs : 11 ∣ sigma 1 u := dvd_trans (by norm_num) (sig81 hu h4)
  rw [heq] at hs
  exact h11 ((Nat.dvd_add_left h11t).mp hs)

theorem main : H1 → H2 → OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk hj h27
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have hmem : 3 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hu0⟩
  have hge : 3 ≤ u.factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hu0).mp (by norm_num; exact h27)
  obtain ⟨r, hr⟩ := fact_ev (p := 3) hsq
  have hj3 : u.factorization 3 % 4 ≠ 2 := fun h => hj 3 hmem (Or.inl ⟨by norm_num, h⟩)
  have h81 : 3 ^ 4 ∣ u :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hu0).mpr (by omega)
  by_cases h11 : 11 ∣ u
  · exact window hu0 (Or.inl rfl) h81 (by rw [pow_two]; exact sq_dv (by norm_num) hsq h11)
  by_cases h13 : 13 ∣ u
  · exact window hu0 (Or.inr rfl) h81 (by rw [pow_two]; exact sq_dv (by norm_num) hsq h13)
  by_cases h4 : u.factorization 3 = 4
  · intro heq
    exact h1 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk hj h27 h11 h13 h4
      (no_one_mod11 hu0 h4 h11 heq) heq
  · exact h2 u hodd hsq hc4 h3 h5 h7 hex hup hlow hA hk hj h27 h11 h13 (by omega)

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
