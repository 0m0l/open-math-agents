import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1
import Mathlib

/-!
# Elimination of prime-power cofactors and exponential prime lower bound for `3 ∣ b`

Reduction of `OMA.R_mo_235576_R3_H2_R1_H1_R1.H2`:
For `b = 3 ^ a * m` (`a ≥ 1`, `3 ∤ m`) satisfying `b ^ 2 - 1 = 2 * (σ(b ^ 2) - b ^ 2)`:
1. Rewrites the condition equivalently as `(3 ^ (2 * a + 1) - 1) * (σ(m ^ 2) - m ^ 2) = m ^ 2 - 1`.
2. Proves unconditionally that `m` cannot be a prime power `p ^ e` (which would force
   `p = 3 ^ (2 * a + 1)`), eliminating all two-prime-factor numbers `b = 3 ^ a * p ^ e`.
3. Proves unconditionally that every prime factor `p ∣ m` satisfies `3 ^ (2 * a + 1) ≤ p`
   (if `p < 3 ^ (2 * a + 1)`, then `2 * σ((3 ^ a * p) ^ 2) ≥ 3 * (3 ^ a * p) ^ 2`, excluding `b`).
4. Splits the remaining cases (`m` having at least two prime factors) by `a = 1` (`H1`, primes
   `≥ 29`, `26 * (σ(m ^ 2) - m ^ 2) = m ^ 2 - 1`) and `2 ≤ a` (`H2`, primes `≥ 3 ^ (2 * a + 1)`).
-/

namespace OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1

open ArithmeticFunction

private lemma sigma_one_mul_ge_mul_sigma {d k : ℕ} (hk : k ≠ 0) :
    sigma 1 d * k ≤ sigma 1 (d * k) := by
  have hsub : d.divisors.image (· * k) ⊆ (d * k).divisors := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have ha_d : a ∣ d := (Nat.mem_divisors.mp ha).1
    have hd_ne : d ≠ 0 := (Nat.mem_divisors.mp ha).2
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right ha_d k, mul_ne_zero hd_ne hk⟩
  calc sigma 1 d * k
      = (∑ a ∈ d.divisors, a) * k := by simp [ArithmeticFunction.sigma_apply]
    _ = ∑ a ∈ d.divisors, a * k := Finset.sum_mul _ _ _
    _ = ∑ x ∈ d.divisors.image (· * k), x := by
          rw [Finset.sum_image]
          intro a _ b _ h
          exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) h
    _ ≤ ∑ x ∈ (d * k).divisors, x := Finset.sum_le_sum_of_subset hsub
    _ = sigma 1 (d * k) := by simp [ArithmeticFunction.sigma_apply]

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩
  simpa using Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hmem

private lemma geom_sum_two_mul_three (k : ℕ) :
    2 * (∑ i ∈ Finset.range k, 3 ^ i) + 1 = 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    nlinarith [pow_succ 3 k]

private lemma two_mul_sigma_three_pow (a : ℕ) :
    2 * sigma 1 (3 ^ (2 * a)) = 3 ^ (2 * a + 1) - 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three]
  have h := geom_sum_two_mul_three (2 * a + 1)
  omega

private lemma geom_sum_mul_sub_nat (p k : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range k, p ^ i) = p ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have h2 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p hp
    zify [hp, h1, h2]
    rw [pow_succ]
    ring

private lemma pair_bound_exp {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hne : 3 ≠ p)
    (hle : p < 3 ^ (2 * a + 1)) :
    3 * (3 ^ a * p) ^ 2 ≤ 2 * sigma 1 ((3 ^ a * p) ^ 2) := by
  have hcop : Nat.Coprime (3 ^ (2 * a)) (p ^ 2) :=
    Nat.coprime_pow_primes (2 * a) 2 Nat.prime_three hp hne
  have hsq : (3 ^ a * p) ^ 2 = 3 ^ (2 * a) * p ^ 2 := by ring
  rw [hsq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hmul2 : 2 * (sigma 1 (3 ^ (2 * a)) * sigma 1 (p ^ 2)) =
      2 * sigma 1 (3 ^ (2 * a)) * sigma 1 (p ^ 2) := (mul_assoc _ _ _).symm
  rw [hmul2, two_mul_sigma_three_pow a, sigma_one_apply_prime_pow hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  have h3a : 3 * (3 ^ (2 * a) * p ^ 2) = 3 ^ (2 * a + 1) * p ^ 2 := by
    rw [pow_succ']
    ring
  rw [h3a]
  have hK : 1 ≤ 3 ^ (2 * a + 1) := Nat.one_le_pow _ 3 (by decide)
  have hle' : p ≤ 3 ^ (2 * a + 1) - 1 := by omega
  have hprod : p ^ 2 ≤ (3 ^ (2 * a + 1) - 1) * (1 + p) := by
    nlinarith
  calc 3 ^ (2 * a + 1) * p ^ 2
      = (3 ^ (2 * a + 1) - 1) * p ^ 2 + p ^ 2 := by
          zify [hK]; ring
    _ ≤ (3 ^ (2 * a + 1) - 1) * p ^ 2 + (3 ^ (2 * a + 1) - 1) * (1 + p) :=
          Nat.add_le_add_left hprod _
    _ = (3 ^ (2 * a + 1) - 1) * (1 + p + p ^ 2) := by ring

private lemma exclude_factor {d b : ℕ} (hb : b ≠ 0) (hd : d ∣ b)
    (h : 3 * d ^ 2 ≤ 2 * sigma 1 (d ^ 2)) :
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2) := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by intro e; simp [e] at hb
  have bound : 3 * (d * k) ^ 2 ≤ 2 * sigma 1 ((d * k) ^ 2) := by
    rw [mul_pow, ← mul_assoc]
    calc
      _ ≤ 2 * sigma 1 (d ^ 2) * k ^ 2 := Nat.mul_le_mul_right _ h
      _ = 2 * (sigma 1 (d ^ 2) * k ^ 2) := mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (sigma_one_mul_ge_mul_sigma (pow_ne_zero 2 hk))
  have hpos := Nat.one_le_pow 2 (d * k) (Nat.pos_of_ne_zero hb)
  omega

/-- Case `3 || b` (`a = 1`), with `m = b / 3` having at least two prime factors, all `≥ 29`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.Nontrivial →
    (∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p) →
    26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

/-- Case `9 ∣ b` (`2 ≤ a`), with `m = b / 3 ^ a` having at least two prime factors, all `≥ 3 ^ (2 * a + 1)`. -/
def H2 : Prop :=
  ∀ a m : ℕ, 2 ≤ a → Odd m → m.primeFactors.Nontrivial →
    (∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p) →
    (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 → False

theorem main : H1 → H2 → OMA.R_mo_235576_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 b hodd hnt h3 hgt heq
  have hb0 : b ≠ 0 := by rintro rfl; simp at hodd
  let a := b.factorization 3
  let m := b / 3 ^ a
  have ha1 : 1 ≤ a := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three hb0).mp h3
  have hdvd3a : 3 ^ a ∣ b := Nat.ordProj_dvd b 3
  have hb_eq : b = 3 ^ a * m := (Nat.mul_div_cancel' hdvd3a).symm
  have h3nd : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hb0
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0, mul_zero] at hb_eq
    exact hb0 hb_eq
  have hodd_m : Odd m := by
    have hbodd : Odd (3 ^ a * m) := hb_eq ▸ hodd
    exact (Nat.odd_mul.mp hbodd).2
  have h3b_eq : 3 * b ^ 2 - 1 = 2 * sigma 1 (b ^ 2) := by
    have hge := self_le_sigma_one (pow_ne_zero 2 hb0)
    have hb2_pos : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
    omega
  have hcop : Nat.Coprime (3 ^ (2 * a)) (m ^ 2) :=
    Nat.Coprime.pow (2 * a) 2 (Nat.prime_three.coprime_iff_not_dvd.mpr h3nd)
  have hsig_mul : 2 * sigma 1 (b ^ 2) = (3 ^ (2 * a + 1) - 1) * sigma 1 (m ^ 2) := by
    have hbsq : b ^ 2 = 3 ^ (2 * a) * m ^ 2 := by rw [hb_eq]; ring
    rw [hbsq, isMultiplicative_sigma.map_mul_of_coprime hcop, ← mul_assoc, two_mul_sigma_three_pow a]
  have heq_m : (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 := by
    have h1K : 1 ≤ 3 ^ (2 * a + 1) := Nat.one_le_pow _ 3 (by decide)
    have h1m : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm0)
    have h1b : 1 ≤ b ^ 2 := Nat.one_le_pow 2 b (Nat.pos_of_ne_zero hb0)
    have hsm : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
    have hbm : b ^ 2 = 3 ^ (2 * a) * m ^ 2 := by rw [hb_eq]; ring
    rw [hsig_mul, hbm] at h3b_eq
    have h3exp : 3 * (3 ^ (2 * a) * m ^ 2) = 3 ^ (2 * a + 1) * m ^ 2 := by
      rw [pow_succ']
      ring
    rw [h3exp] at h3b_eq
    have h1Km : 1 ≤ 3 ^ (2 * a + 1) * m ^ 2 := Nat.mul_pos h1K h1m
    zify [h1K, h1m, hsm, h1Km] at h3b_eq ⊢
    nlinarith
  have hm_gt1 : 1 < m := by
    obtain ⟨p, hp_mem, q, hq_mem, hpq⟩ := hnt
    have hpick : ∃ r ∈ b.primeFactors, r ≠ 3 := by
      by_cases hp3 : p = 3
      · subst hp3; exact ⟨q, hq_mem, hpq.symm⟩
      · exact ⟨p, hp_mem, hp3⟩
    obtain ⟨r, hr_mem, hr3⟩ := hpick
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hrd : r ∣ b := Nat.dvd_of_mem_primeFactors hr_mem
    rw [hb_eq] at hrd
    rcases hrp.dvd_mul.mp hrd with hpow | hm_dvd
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp (hrp.dvd_of_dvd_pow hpow)) hr3
    · exact lt_of_lt_of_le hrp.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hm_dvd)
  have hm_nt : m.primeFactors.Nontrivial := by
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm_gt1.ne'
    have hpd : p ∣ m := Nat.minFac_dvd m
    have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hm0⟩
    by_contra hm_not_nt
    have hcard : m.primeFactors.card ≤ 1 := by
      by_contra hlt
      exact hm_not_nt (Finset.one_lt_card.mp (by omega))
    have hsub : m.primeFactors = {p} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        exact Finset.card_le_one.mp hcard q hq p hpmem
      · rintro rfl
        exact hpmem
    let e := m.factorization p
    have hm_pow : p ^ e = m := by
      have hprod := Nat.prod_factorization_pow_eq_self hm0
      rw [Finsupp.prod, Nat.support_factorization, hsub, Finset.prod_singleton] at hprod
      exact hprod
    have he1 : 1 ≤ e := (hp.dvd_iff_one_le_factorization hm0).mp hpd
    have hm_sq : m ^ 2 = p ^ (2 * e) := by rw [← hm_pow]; ring
    have hsig_m : sigma 1 (m ^ 2) - m ^ 2 = ∑ i ∈ Finset.range (2 * e), p ^ i := by
      rw [hm_sq, sigma_one_apply_prime_pow hp, Finset.sum_range_succ]
      omega
    have hpm_eq : (p - 1) * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 := by
      rw [hsig_m, hm_sq]
      exact geom_sum_mul_sub_nat p (2 * e) hp.one_le
    have hSpos : 0 < sigma 1 (m ^ 2) - m ^ 2 := by
      rw [hsig_m]
      have h0 : 0 ∈ Finset.range (2 * e) := Finset.mem_range.mpr (by omega)
      have hpos : 0 < p ^ 0 := by simp
      exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0)
    have hmul_eq : (3 ^ (2 * a + 1) - 1) * (sigma 1 (m ^ 2) - m ^ 2) =
        (p - 1) * (sigma 1 (m ^ 2) - m ^ 2) := heq_m.trans hpm_eq.symm
    have hsub_eq : 3 ^ (2 * a + 1) - 1 = p - 1 := Nat.eq_of_mul_eq_mul_right hSpos hmul_eq
    have h1K : 1 ≤ 3 ^ (2 * a + 1) := Nat.one_le_pow _ 3 (by decide)
    have hp_eq : p = 3 ^ (2 * a + 1) := by
      have := hp.one_le
      omega
    have h3dp : 3 ∣ p := by
      rw [hp_eq]
      exact dvd_pow_self 3 (by omega)
    exact h3nd (dvd_trans h3dp hpd)
  have hbound : ∀ p : ℕ, p.Prime → p ∣ m → 3 ^ (2 * a + 1) ≤ p := by
    intro p hp hpd
    by_contra hlt
    push Not at hlt
    have hp3 : 3 ≠ p := by
      rintro rfl
      exact h3nd hpd
    have hd_dvd : 3 ^ a * p ∣ b := by
      rw [hb_eq]
      exact Nat.mul_dvd_mul_left (3 ^ a) hpd
    exact exclude_factor hb0 hd_dvd (pair_bound_exp ha1 hp hp3 hlt) heq
  by_cases ha_eq : a = 1
  · have h29 : ∀ p : ℕ, p.Prime → p ∣ m → 29 ≤ p := by
      intro p hp hpd
      have hp27 := hbound p hp hpd
      rw [ha_eq] at hp27
      have hp27_ne : p ≠ 27 := by rintro rfl; norm_num at hp
      have hp28_ne : p ≠ 28 := by rintro rfl; norm_num at hp
      omega
    have heq26 : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1 := by
      rw [ha_eq] at heq_m
      simpa using heq_m
    exact h1 m hodd_m hm_nt h29 heq26
  · exact h2 a m (by omega) hodd_m hm_nt hbound heq_m

end OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1
