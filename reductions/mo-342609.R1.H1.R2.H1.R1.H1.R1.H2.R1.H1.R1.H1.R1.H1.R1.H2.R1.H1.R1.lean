import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Reduction mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1 of step
-- mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @bigdegenenergy
-- Here v3(u) = 4 and 5, 7, 11, 13 do not divide u, so every other prime factor is at least 17
-- (23 is excluded because 23 = 1 mod 11).
-- Pair window (lemma window2): if 3^4, p^2 and q^2 divide u, then
-- sigma(u) >= 121 (1 + p + p^2)(1 + q + q^2) A w and u + phi(u) <= (81 p^2 q^2 + 54 p(p-1) q(q-1)) A w.
-- The numerical test excludes 17 with any q < 59 and 19 with any q < 41.
-- Left: 17 | u, other primes at least 59 (H1); 19 | u but not 17, other primes at least 41 (H2);
-- 17, 19 do not divide u, all primes except 3 at least 29 (H3).

namespace OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction Finset

/-- 17 divides u; every other prime factor except 3 is at least 59. -/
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
  17 ∣ u → (∀ p ∈ u.primeFactors, p = 3 ∨ p = 17 ∨ 59 ≤ p) →
  sigma 1 u ≠ u + u.totient

/-- 17 does not divide u, 19 divides u; every other prime factor except 3 is at least 41. -/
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
  27 ∣ u → ¬ 11 ∣ u → ¬ 13 ∣ u → u.factorization 3 = 4 →
  (∀ p ∈ u.primeFactors, p % 11 ≠ 1) →
  ¬ 17 ∣ u → 19 ∣ u → (∀ p ∈ u.primeFactors, p = 3 ∨ p = 19 ∨ 41 ≤ p) →
  sigma 1 u ≠ u + u.totient

/-- 17 and 19 do not divide u; every prime factor except 3 is at least 29. -/
def H3 : Prop := ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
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
  ¬ 17 ∣ u → ¬ 19 ∣ u → (∀ p ∈ u.primeFactors, p = 3 ∨ 29 ≤ p) →
  sigma 1 u ≠ u + u.totient

lemma sqd {u p : ℕ} (hp : p.Prime) (hs : IsSquare u) (hd : p ∣ u) : p ^ 2 ∣ u := by
  obtain ⟨k, rfl⟩ := hs
  have hpk : p ∣ k := by
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h <;> exact h
  rw [pow_two]
  exact Nat.mul_dvd_mul hpk hpk

lemma lesg {w : ℕ} (hw : w ≠ 0) : w ≤ sigma 1 w := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self w hw)

lemma siglo {p : ℕ} (hp : p.Prime) (c k : ℕ) :
    p ^ c * (∑ j ∈ range (k + 1), p ^ j) ≤ sigma 1 (p ^ (c + k)) := by
  rw [sigma_one_apply_prime_pow hp, show c + k + 1 = c + (k + 1) by omega,
    Finset.sum_range_add (fun j => p ^ j) c (k + 1), Finset.mul_sum]
  simp only [pow_add]
  exact Nat.le_add_left _ _

lemma splitp {u p m : ℕ} (hp : p.Prime) (hu : u ≠ 0) (hd : p ^ m ∣ u) :
    ∃ c w, ¬ p ∣ w ∧ u = p ^ (c + m) * w := by
  obtain ⟨e, w, hw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu p hp.ne_one
  have cop : Nat.Coprime (p ^ m) w :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hw).pow_left _
  have h1 : p ^ m ∣ p ^ e := cop.dvd_of_dvd_mul_right hd
  have h2 : m ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp h1
  exact ⟨e - m, w, hw, by rw [Nat.sub_add_cancel h2]⟩

lemma ndvd_pow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (k : ℕ) : ¬ p ∣ q ^ k := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

lemma geo2 (p : ℕ) : ∑ j ∈ range (2 + 1), p ^ j = 1 + p + p ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

lemma fin_close (A B C w t S P Q K : ℕ) (hpos : 0 < A * B * C * w) (ht : t ≤ w)
    (hnum : 81 * P + 54 * K < 121 * Q)
    (hl : A * 121 * (B * C * Q) * w ≤ S)
    (he : S = A * 81 * (B * C * P * w) + A * 54 * (B * C * K * t)) : False := by
  have h1 : A * B * C * t * K ≤ A * B * C * w * K :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ht)
  have h2 : A * B * C * w * (81 * P + 54 * K) < A * B * C * w * (121 * Q) :=
    Nat.mul_lt_mul_of_pos_left hnum hpos
  have e1 : A * 121 * (B * C * Q) * w = A * B * C * w * (121 * Q) := by ring
  have e2 : A * 81 * (B * C * P * w) + A * 54 * (B * C * K * t) =
      A * B * C * w * (81 * P) + 54 * (A * B * C * t * K) := by ring
  have e3 : A * B * C * w * (81 * P + 54 * K) =
      A * B * C * w * (81 * P) + 54 * (A * B * C * w * K) := by ring
  omega

/-- Pair window: 3^4, p^2 and q^2 dividing u is impossible when the numerical test holds. -/
lemma window2 {u p q : ℕ} (hu : u ≠ 0) (hp : p.Prime) (hq : q.Prime) (hp3 : p ≠ 3)
    (hq3 : q ≠ 3) (hpq : p ≠ q) (h81 : 3 ^ 4 ∣ u) (hpp : p ^ 2 ∣ u) (hqq : q ^ 2 ∣ u)
    (hnum : 81 * (p * p * (q * q)) + 54 * (p * (p - 1) * (q * (q - 1))) <
      121 * ((1 + p + p ^ 2) * (1 + q + q ^ 2))) :
    sigma 1 u ≠ u + u.totient := by
  obtain ⟨c, v, hv, rfl⟩ := splitp Nat.prime_three hu h81
  have hv0 : v ≠ 0 := by rintro rfl; simp at hu
  have hpv : p ^ 2 ∣ v :=
    (Nat.Coprime.pow _ _ ((Nat.coprime_primes hp Nat.prime_three).mpr hp3)).dvd_of_dvd_mul_left hpp
  obtain ⟨d, v', hv', rfl⟩ := splitp hp hv0 hpv
  have hv'0 : v' ≠ 0 := by rintro rfl; simp at hv0
  have hqv : q ^ 2 ∣ v' := by
    have c1 : Nat.Coprime (q ^ 2) (3 ^ (c + 4)) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hq Nat.prime_three).mpr hq3)
    have c2 : Nat.Coprime (q ^ 2) (p ^ (d + 2)) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hp).mpr (Ne.symm hpq))
    have h1 := c1.dvd_of_dvd_mul_left hqq
    exact c2.dvd_of_dvd_mul_left h1
  obtain ⟨f, w, hw, rfl⟩ := splitp hq hv'0 hqv
  have hw0 : w ≠ 0 := by rintro rfl; simp at hv'0
  have c3 : Nat.Coprime (3 ^ (c + 4)) (p ^ (d + 2) * (q ^ (f + 2) * w)) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hv).pow_left _
  have cp : Nat.Coprime (p ^ (d + 2)) (q ^ (f + 2) * w) :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hv').pow_left _
  have cq : Nat.Coprime (q ^ (f + 2)) w :=
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr hw).pow_left _
  rw [isMultiplicative_sigma.map_mul_of_coprime c3, isMultiplicative_sigma.map_mul_of_coprime cp,
    isMultiplicative_sigma.map_mul_of_coprime cq,
    Nat.totient_mul c3, Nat.totient_mul cp, Nat.totient_mul cq,
    Nat.totient_prime_pow Nat.prime_three (by omega),
    Nat.totient_prime_pow hp (by omega), Nat.totient_prime_pow hq (by omega)]
  have s3 := siglo Nat.prime_three c 4
  have sp := siglo hp d 2
  have sq := siglo hq f 2
  have e3 : ∑ j ∈ range (4 + 1), 3 ^ j = 121 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  rw [e3] at s3
  rw [geo2] at sp sq
  have sw := lesg hw0
  have tw := Nat.totient_le w
  have lower := Nat.mul_le_mul s3 (Nat.mul_le_mul sp (Nat.mul_le_mul sq sw))
  have pos : 0 < 3 ^ c * p ^ d * q ^ f * w := by
    have := hp.pos
    have := hq.pos
    positivity
  generalize sigma 1 (3 ^ (c + 4)) = S3 at lower ⊢
  generalize sigma 1 (p ^ (d + 2)) = Sp at lower ⊢
  generalize sigma 1 (q ^ (f + 2)) = Sq at lower ⊢
  generalize sigma 1 w = Sw at lower ⊢
  intro h
  have r1 : c + 4 - 1 = c + 3 := by omega
  have r2 : d + 2 - 1 = d + 1 := by omega
  have r3 : f + 2 - 1 = f + 1 := by omega
  rw [r1, r2, r3] at h
  have q1 : (3 : ℕ) ^ (c + 4) = 3 ^ c * 81 := by rw [pow_add]; norm_num
  have q2 : (3 : ℕ) ^ (c + 3) * (3 - 1) = 3 ^ c * 54 := by rw [pow_add]; norm_num; ring
  have q3 : p ^ (d + 2) = p ^ d * (p * p) := by rw [pow_add]; ring
  have q4 : p ^ (d + 1) * (p - 1) = p ^ d * (p * (p - 1)) := by rw [pow_add]; ring
  have q5 : q ^ (f + 2) = q ^ f * (q * q) := by rw [pow_add]; ring
  have q6 : q ^ (f + 1) * (q - 1) = q ^ f * (q * (q - 1)) := by rw [pow_add]; ring
  rw [q1, q3, q5] at h
  have h' : S3 * (Sp * (Sq * Sw)) = 3 ^ c * 81 * (p ^ d * q ^ f * (p * p * (q * q)) * w) +
      3 ^ c * 54 * (p ^ d * q ^ f * (p * (p - 1) * (q * (q - 1))) * w.totient) := by
    rw [h, q2, q4, q6]
    ring
  apply fin_close (3 ^ c) (p ^ d) (q ^ f) w w.totient (S3 * (Sp * (Sq * Sw)))
    (p * p * (q * q)) ((1 + p + p ^ 2) * (1 + q + q ^ 2)) (p * (p - 1) * (q * (q - 1)))
    pos tw hnum _ h'
  calc 3 ^ c * 121 * (p ^ d * q ^ f * ((1 + p + p ^ 2) * (1 + q + q ^ 2))) * w
      = 3 ^ c * 121 * (p ^ d * (1 + p + p ^ 2) * (q ^ f * (1 + q + q ^ 2) * w)) := by ring
    _ ≤ S3 * (Sp * (Sq * Sw)) := by
        have := lower
        calc 3 ^ c * 121 * (p ^ d * (1 + p + p ^ 2) * (q ^ f * (1 + q + q ^ 2) * w))
            = 3 ^ c * 121 * (p ^ d * (1 + p + p ^ 2) * (q ^ f * (1 + q + q ^ 2) * w)) := rfl
          _ ≤ S3 * (Sp * (Sq * Sw)) := this

lemma pmem {u p : ℕ} (hp : p ∈ u.primeFactors) : p.Prime ∧ p ∣ u :=
  ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

lemma small17 (p : ℕ) (hpr : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (h7 : p ≠ 7)
    (h11 : p ≠ 11) (h13 : p ≠ 13) (hlt : p < 17) : False := by
  interval_cases p
  all_goals first | omega | (norm_num at hpr)

lemma small29 (p : ℕ) (hpr : p.Prime) (hge : 17 ≤ p) (hlt : p < 29) (h17 : p ≠ 17)
    (h19 : p ≠ 19) (h1 : p % 11 ≠ 1) : False := by
  interval_cases p
  all_goals first | omega | (norm_num at hpr)

lemma tab17 (q : ℕ) (hqr : q.Prime) (hge : 17 ≤ q) (hlt : q < 59) (h17 : q ≠ 17)
    (h1 : q % 11 ≠ 1) :
    81 * (17 * 17 * (q * q)) + 54 * (17 * (17 - 1) * (q * (q - 1))) <
      121 * ((1 + 17 + 17 ^ 2) * (1 + q + q ^ 2)) := by
  interval_cases q
  all_goals first | omega | (norm_num at hqr) | norm_num

lemma tab19 (q : ℕ) (hqr : q.Prime) (hge : 17 ≤ q) (hlt : q < 41) (h17 : q ≠ 17)
    (h19 : q ≠ 19) (h1 : q % 11 ≠ 1) :
    81 * (19 * 19 * (q * q)) + 54 * (19 * (19 - 1) * (q * (q - 1))) <
      121 * ((1 + 19 + 19 ^ 2) * (1 + q + q ^ 2)) := by
  interval_cases q
  all_goals first | omega | (norm_num at hqr) | norm_num

theorem main : H1 → H2 → H3 →
    OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 h3 u hodd hsq hc4 h3d h5 h7 hex hup hlow hA hk hj h27 h11 h13 h4 h1m
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  have h81 : 3 ^ 4 ∣ u := by
    have := Nat.ordProj_dvd u 3
    rw [h4] at this
    exact this
  -- every prime factor other than 3 is at least 17
  have hbig : ∀ p ∈ u.primeFactors, p = 3 ∨ 17 ≤ p := by
    intro p hp
    obtain ⟨hpr, hpd⟩ := pmem hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpd)
    by_contra hc
    have hlt : p < 17 := by omega
    exact small17 p hpr h2 (by omega) (by rintro rfl; exact h5 hpd) (by rintro rfl; exact h7 hpd)
      (by rintro rfl; exact h11 hpd) (by rintro rfl; exact h13 hpd) hlt
  have W : ∀ p q : ℕ, p ∈ u.primeFactors → q ∈ u.primeFactors → p ≠ 3 → q ≠ 3 → p ≠ q →
      81 * (p * p * (q * q)) + 54 * (p * (p - 1) * (q * (q - 1))) <
        121 * ((1 + p + p ^ 2) * (1 + q + q ^ 2)) → sigma 1 u ≠ u + u.totient := by
    intro p q hp hq hp3 hq3 hpq hnum
    obtain ⟨hpr, hpd⟩ := pmem hp
    obtain ⟨hqr, hqd⟩ := pmem hq
    exact window2 hu0 hpr hqr hp3 hq3 hpq h81 (sqd hpr hsq hpd) (sqd hqr hsq hqd) hnum
  by_cases h17 : 17 ∣ u
  · have m17 : 17 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17, hu0⟩
    by_cases hall : ∀ p ∈ u.primeFactors, p = 3 ∨ p = 17 ∨ 59 ≤ p
    · exact h1 u hodd hsq hc4 h3d h5 h7 hex hup hlow hA hk hj h27 h11 h13 h4 h1m h17 hall
    · push Not at hall
      obtain ⟨q, hq, hq3, hq17, hq59⟩ := hall
      obtain ⟨hqr, hqd⟩ := pmem hq
      have hq1 := h1m q hq
      rcases hbig q hq with h | h
      · exact absurd h hq3
      apply W 17 q m17 hq (by norm_num) hq3 (Ne.symm hq17)
      exact tab17 q hqr h (by omega) hq17 hq1
  · by_cases h19 : 19 ∣ u
    · have m19 : 19 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hu0⟩
      by_cases hall : ∀ p ∈ u.primeFactors, p = 3 ∨ p = 19 ∨ 41 ≤ p
      · exact h2 u hodd hsq hc4 h3d h5 h7 hex hup hlow hA hk hj h27 h11 h13 h4 h1m h17 h19 hall
      · push Not at hall
        obtain ⟨q, hq, hq3, hq19, hq41⟩ := hall
        obtain ⟨hqr, hqd⟩ := pmem hq
        have hq1 := h1m q hq
        have hq17 : q ≠ 17 := by rintro rfl; exact h17 hqd
        rcases hbig q hq with h | h
        · exact absurd h hq3
        apply W 19 q m19 hq (by norm_num) hq3 (Ne.symm hq19)
        exact tab19 q hqr h (by omega) hq17 hq19 hq1
    · apply h3 u hodd hsq hc4 h3d h5 h7 hex hup hlow hA hk hj h27 h11 h13 h4 h1m h17 h19
      intro p hp
      obtain ⟨hpr, hpd⟩ := pmem hp
      have hp1 := h1m p hp
      rcases hbig p hp with h | h
      · exact Or.inl h
      right
      by_contra hc
      have hlt : p < 29 := by omega
      have hp17 : p ≠ 17 := by rintro rfl; exact h17 hpd
      have hp19 : p ≠ 19 := by rintro rfl; exact h19 hpd
      exact small29 p hpr h hlt hp17 hp19 hp1

end OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
