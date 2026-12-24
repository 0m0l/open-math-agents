import OMAReductions.R_oeis_a228947_R1_H3_R2
import Mathlib

/-!
# Reduction `oeis-a228947.R1.H3.R2.H2.R1`

Unconditionally establishes for any odd `m` with `5 ≤ ω(m)` satisfying
`σ(m²) = m² + φ(m²)`:
1. `m ∣ σ(m²)` (from `φ(m²) = m * φ(m)`).
2. The strict golden-ratio inequality `m * φ(m) + φ(m)² < m²`
   (from the multiplicative prime-power inequality `σ(m²) * φ(m) < m³`).

Splits `OMA.R_oeis_a228947_R1_H3_R2.H2` by `3 ∣ m` (`H1`) vs `¬ 3 ∣ m` (`H2`),
supplying both proved structural constraints to each branch.
-/

namespace OMA.R_oeis_a228947_R1_H3_R2_H2_R1

private lemma totient_sq_eq (m : ℕ) (hm : 0 < m) :
    Nat.totient (m ^ 2) = m * Nat.totient m := by
  have _ := hm
  have h1 : (Nat.totient (m ^ 2) : ℚ) =
      ((m ^ 2 : ℕ) : ℚ) * ∏ p ∈ (m ^ 2).primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors (m ^ 2)
  have h2 : (Nat.totient m : ℚ) =
      (m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors m
  have hpf : (m ^ 2).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_pow m (by norm_num : 2 ≠ 0)]
  have hq : (Nat.totient (m ^ 2) : ℚ) = ((m * Nat.totient m : ℕ) : ℚ) := by
    rw [h1, hpf, Nat.cast_mul, h2, Nat.cast_pow]
    ring
  exact_mod_cast hq

private lemma dvd_sigma_sq_of_eq (m : ℕ) (hm : 0 < m)
    (h : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    m ∣ ArithmeticFunction.sigma 1 (m ^ 2) := by
  rw [h, totient_sq_eq m hm]
  exact ⟨m + Nat.totient m, by ring⟩

private lemma sigma_sq_mul_totient_prime_pow_lt {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ArithmeticFunction.sigma 1 (p ^ (2 * k)) * Nat.totient (p ^ k) < p ^ (3 * k) := by
  have hp_pos : 0 < p := hp.pos
  have hp1 : 1 ≤ p := hp_pos
  have hsig : ArithmeticFunction.sigma 1 (p ^ (2 * k)) * (p - 1) + 1 = p ^ (2 * k + 1) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    have h := geom_sum_mul (p : ℤ) (2 * k + 1)
    have hcast :
        (((∑ i ∈ Finset.range (2 * k + 1), p ^ i) * (p - 1) + 1 : ℕ) : ℤ) =
          ((p ^ (2 * k + 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hp1]
      linarith
    exact_mod_cast hcast
  have hsig_lt : ArithmeticFunction.sigma 1 (p ^ (2 * k)) * (p - 1) < p ^ (2 * k + 1) := by
    omega
  have htot : Nat.totient (p ^ k) = p ^ (k - 1) * (p - 1) :=
    Nat.totient_prime_pow hp hk
  rw [htot]
  calc
    ArithmeticFunction.sigma 1 (p ^ (2 * k)) * (p ^ (k - 1) * (p - 1))
        = (ArithmeticFunction.sigma 1 (p ^ (2 * k)) * (p - 1)) * p ^ (k - 1) := by ring
    _ < p ^ (2 * k + 1) * p ^ (k - 1) :=
        Nat.mul_lt_mul_of_pos_right hsig_lt (pow_pos hp_pos (k - 1))
    _ = p ^ (3 * k) := by
        rw [← pow_add]
        congr 1
        omega

private lemma nat_prod_lt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f g : ι → ℕ) (hpos : ∀ i ∈ s, 0 < f i) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hlt a (by simp)
  | cons a t ha ht ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 < f a := hpos a (by simp)
    have hga : f a < g a := hlt a (by simp)
    have hft : 0 < ∏ i ∈ t, f i := Finset.prod_pos (fun i hi => hpos i (by simp [hi]))
    have hgt : ∏ i ∈ t, f i < ∏ i ∈ t, g i :=
      ih (fun i hi => hpos i (by simp [hi])) (fun i hi => hlt i (by simp [hi]))
    exact lt_trans (Nat.mul_lt_mul_of_pos_right hga hft)
      (Nat.mul_lt_mul_of_pos_left hgt (lt_trans hfa hga))

private lemma isMul_map_prod (f : ℕ → ℕ) (h1 : f 1 = 1)
    (hmul : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℕ)
    (hpw : (s : Set ι).Pairwise (fun i j => Nat.Coprime (g i) (g j))) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [h1]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : Nat.Coprime (g a) (∏ i ∈ t, g i) :=
      Nat.Coprime.prod_right fun i hi =>
        hpw (by simp) (by simp [hi]) (fun h => ha (h ▸ hi))
    rw [hmul hcop, ih (hpw.mono (by simp))]

private lemma sigma_sq_mul_totient_lt (m : ℕ) (hm : 1 < m) :
    ArithmeticFunction.sigma 1 (m ^ 2) * Nat.totient m < m ^ 3 := by
  have hm_ne : m ≠ 0 := by omega
  have hfac : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
    have h := Nat.prod_factorization_pow_eq_self hm_ne
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hpw : (m.primeFactors : Set ℕ).Pairwise
      (fun p q => Nat.Coprime (p ^ m.factorization p) (q ^ m.factorization q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hpw2 : (m.primeFactors : Set ℕ).Pairwise
      (fun p q => Nat.Coprime (p ^ (2 * m.factorization p)) (q ^ (2 * m.factorization q))) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hfac_sq : m ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
    conv_lhs => rw [← hfac]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  have hsig_prod : ArithmeticFunction.sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [hfac_sq]
    exact isMul_map_prod (ArithmeticFunction.sigma 1)
      ArithmeticFunction.isMultiplicative_sigma.map_one
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime _ _ hpw2
  have htot_prod : Nat.totient m =
      ∏ p ∈ m.primeFactors, Nat.totient (p ^ m.factorization p) := by
    conv_lhs => rw [← hfac]
    exact isMul_map_prod Nat.totient Nat.totient_one Nat.totient_mul _ _ hpw
  have hpow_prod : m ^ 3 = ∏ p ∈ m.primeFactors, p ^ (3 * m.factorization p) := by
    conv_lhs => rw [← hfac]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_comm]
  rw [hsig_prod, htot_prod, ← Finset.prod_mul_distrib, hpow_prod]
  have hne : m.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have := Nat.primeFactors_eq_empty.mp he
    omega
  refine nat_prod_lt_prod m.primeFactors hne _ _ ?_ ?_
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hkp : 0 < m.factorization p := Nat.pos_of_ne_zero (by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
    have hsig_pos : 0 < ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p)) := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hpp]
      exact Finset.sum_pos (fun i _ => pow_pos hpp.pos i) (by simp)
    have htot_pos : 0 < Nat.totient (p ^ m.factorization p) :=
      Nat.totient_pos.mpr (pow_pos hpp.pos _)
    exact Nat.mul_pos hsig_pos htot_pos
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hkp : 0 < m.factorization p := Nat.pos_of_ne_zero (by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
    exact sigma_sq_mul_totient_prime_pow_lt hpp hkp

private lemma golden_ratio_bound (m : ℕ) (hm : 1 < m)
    (h : ArithmeticFunction.sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2 := by
  have hpos : 0 < m := by omega
  have hlt := sigma_sq_mul_totient_lt m hm
  rw [h, totient_sq_eq m hpos] at hlt
  have hlhs : (m ^ 2 + m * Nat.totient m) * Nat.totient m =
      m * (m * Nat.totient m + Nat.totient m ^ 2) := by ring
  have hrhs : m ^ 3 = m * m ^ 2 := by ring
  rw [hlhs, hrhs] at hlt
  exact Nat.lt_of_mul_lt_mul_left hlt

/-- Odd `m` with `5 ≤ ω(m)` and `3 ∣ m`, enriched with `m ∣ σ(m²)` and `m * φ(m) + φ(m)² < m²`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 5 ≤ m.primeFactors.card → 3 ∣ m →
    m ∣ ArithmeticFunction.sigma 1 (m ^ 2) →
    m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2 →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

/-- Odd `m` with `5 ≤ ω(m)` and `¬ 3 ∣ m`, enriched with `m ∣ σ(m²)` and `m * φ(m) + φ(m)² < m²`. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 5 ≤ m.primeFactors.card → ¬ 3 ∣ m →
    m ∣ ArithmeticFunction.sigma 1 (m ^ 2) →
    m * Nat.totient m + Nat.totient m ^ 2 < m ^ 2 →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R2.H2 := by
  intro h1 h2 m hodd hcard he
  have hm1 : 1 < m := by
    have hpos : 0 < m.primeFactors.card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact lt_of_lt_of_le (Nat.prime_of_mem_primeFactors hp).one_lt
      (Nat.le_of_dvd (by rcases hodd with ⟨k, rfl⟩; omega) (Nat.dvd_of_mem_primeFactors hp))
  have hdiv := dvd_sigma_sq_of_eq m (by omega) he
  have hgr := golden_ratio_bound m hm1 he
  by_cases h3 : 3 ∣ m
  · exact h1 m hodd hcard h3 hdiv hgr he
  · exact h2 m hodd hcard h3 hdiv hgr he

end OMA.R_oeis_a228947_R1_H3_R2_H2_R1
