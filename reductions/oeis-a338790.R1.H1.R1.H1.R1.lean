import OMAReductions.R_oeis_a338790_R1_H1_R1
import Mathlib

-- Reduction oeis-a338790.R1.H1.R1.H1.R1 of step oeis-a338790.R1.H1.R1.H1
-- Credit: @josephabickel

/-!
# 2-adic classification of the n ≡ 2 (mod 4) equation rad n ^ 2 = sigma 1 n

The assigned step asks: if 0 < n, n % 4 = 2, some prime square divides n,
rad n ^ 2 = sigma 1 n, and the mixed-exponent structure of a solution holds,
then n = 1782.

Writing n = 2 m with m odd, the equation becomes 4 * (rad m) ^ 2 = 3 * sigma 1 m,
so the 2-valuation of sigma 1 m is exactly 2. After the even-exponent primes
are stripped (they contribute odd sigma), at most two odd primes can carry an
odd exponent, and the Broughan–De Koninck–Kátai–Luca inequality forces one of
those exponents to be 1. The only surviving shapes are then:

* H1: a single odd prime p ≡ 3 (mod 8) of exponent one (the shape of
  1782 = 2 * 3^4 * 11);
* H2: two odd primes ≡ 1 (mod 4), one of exponent one and the other of
  exponent ≡ 1 (mod 4).

Every other 2-adic configuration makes the valuations differ, so cannot be a
solution. The two remaining shapes are the open cores (JIS 15 (2012) Art. 12.7.5,
Lemma 1, specialised to v2(n) = 1).
-/

namespace OMA.R_oeis_a338790_R1_H1_R1_H1_R1

open OMA.S_oeis_a338790
open OMA.R_oeis_a338790_R1
open ArithmeticFunction

/-- The 1782 shape: a single odd prime ≡ 3 (mod 8) of exponent one, all other
odd exponents even. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 2 → (∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n) →
    rad n ^ 2 = sigma 1 n →
    (2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q)) →
    (∃ p : ℕ, p.Prime ∧ p % 8 = 3 ∧ n.factorization p = 1 ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ p → Even (n.factorization q))) →
    n = 1782

/-- The two-prime shape: one odd prime ≡ 1 (mod 4) of exponent one, a second
odd prime ≡ 1 (mod 4) of exponent ≡ 1 (mod 4), and all other odd exponents even. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 4 = 2 → (∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n) →
    rad n ^ 2 = sigma 1 n →
    (2 ∣ n ∧ (∃ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∃ q ∈ n.primeFactors, 2 ≤ n.factorization q)) →
    (∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≠ r ∧ p % 4 = 1 ∧ r % 4 = 1 ∧
      n.factorization p = 1 ∧ n.factorization r % 4 = 1 ∧
      (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ p → q ≠ r → Even (n.factorization q))) →
    n = 1782

lemma two_dvd_of_mod4 {n : ℕ} (h : n % 4 = 2) : 2 ∣ n := by
  have : n % 2 = 0 := by omega
  exact even_iff_two_dvd.mp (Nat.even_iff.mpr this)

lemma n_eq_two_mul {n : ℕ} (h : n % 4 = 2) : n = 2 * (n / 2) :=
  (Nat.mul_div_cancel' (two_dvd_of_mod4 h)).symm

lemma odd_of_mod4 {n : ℕ} (h : n % 4 = 2) : Odd (n / 2) := by
  have : (n / 2) % 2 = 1 := by omega
  exact Nat.odd_iff.mpr this

lemma pos_half {n : ℕ} (hn : 0 < n) (h : n % 4 = 2) : 0 < n / 2 := by
  have := n_eq_two_mul h
  omega

lemma odd_factorization_two {t : ℕ} (ht : Odd t) : t.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun h =>
    (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h)

lemma factorization_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).factorization 2 = a.factorization 2 + b.factorization 2 := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

lemma primeFactors_two_mul_odd {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    (2 * m).primeFactors = insert 2 m.primeFactors := by
  have h2 : (2 : ℕ).primeFactors = {2} := by
    rw [← pow_one (2 : ℕ), Nat.primeFactors_prime_pow (by decide) Nat.prime_two, pow_one]
  rw [Nat.primeFactors_mul (by norm_num) (by omega), h2, Finset.singleton_union]

lemma rad_two_mul_odd {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    rad (2 * m) = 2 * rad m := by
  unfold rad
  rw [primeFactors_two_mul_odd hm hodd, Finset.prod_insert]
  intro h
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors h))

lemma rad_odd {m : ℕ} (hm : 0 < m) (hodd : Odd m) : Odd (rad m) := by
  unfold rad
  by_contra he
  rw [Nat.not_odd_iff_even] at he
  have : 2 ∣ m :=
    (even_iff_two_dvd.mp he).trans (Nat.prod_primeFactors_dvd m)
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr this)

lemma sigma_two_mul_odd {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    sigma 1 (2 * m) = 3 * sigma 1 m := by
  have hc : (2 : ℕ).gcd m = 1 := (Nat.coprime_two_left.mpr hodd).gcd_eq_one
  have h2 : sigma 1 (2 : ℕ) = 3 := by
    rw [← pow_one (2 : ℕ), sig_one Nat.prime_two]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, h2]

lemma v2_four_odd_sq {r : ℕ} (hr : Odd r) (hpos : 0 < r) :
    (4 * r ^ 2).factorization 2 = 2 := by
  have h4 : (4 : ℕ).factorization 2 = 2 := by
    have : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, Nat.factorization_pow, Nat.prime_two.factorization, Finsupp.smul_single]
    simp
  have hr0 : r ^ 2 ≠ 0 := by positivity
  rw [factorization_two_mul (by norm_num) hr0, h4, odd_factorization_two (hr.pow)]

lemma v2_sigma_of_eq {m : ℕ} (hm : 0 < m) (hodd : Odd m)
    (heq : 4 * (rad m) ^ 2 = 3 * sigma 1 m) :
    (sigma 1 m).factorization 2 = 2 := by
  have hrad : Odd (rad m) := rad_odd hm hodd
  have hL : (4 * (rad m) ^ 2).factorization 2 = 2 :=
    v2_four_odd_sq hrad (by
      unfold rad
      exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hsig0 : sigma 1 m ≠ 0 := (sigma_pos 1 m (ne_of_gt hm)).ne'
  have hR : (3 * sigma 1 m).factorization 2 = (sigma 1 m).factorization 2 := by
    rw [factorization_two_mul (by norm_num) hsig0, odd_factorization_two (by decide)]
    simp
  rw [heq] at hL
  exact hR.symm.trans hL

lemma eq_four {n : ℕ} (hn : 0 < n) (h4 : n % 4 = 2)
    (heq : rad n ^ 2 = sigma 1 n) :
    4 * (rad (n / 2)) ^ 2 = 3 * sigma 1 (n / 2) := by
  have n2 := n_eq_two_mul h4
  have hm := pos_half hn h4
  have hodd := odd_of_mod4 h4
  have heq' := heq
  rw [n2, rad_two_mul_odd hm hodd, sigma_two_mul_odd hm hodd, mul_pow] at heq'
  have : (2 : ℕ) ^ 2 = 4 := by norm_num
  rw [this] at heq'
  exact heq'

lemma sum_odd_parity {s : Finset ℕ} {f : ℕ → ℕ} (h : ∀ i ∈ s, Odd (f i)) :
    Even (∑ i ∈ s, f i) ↔ Even s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have ha' : Odd (f a) := h a (by simp)
    have ih' : Even (∑ i ∈ s, f i) ↔ Even s.card :=
      ih (fun i hi => h i (by simp [hi]))
    constructor
    · intro hE
      have : ¬ Even (∑ i ∈ s, f i) := by
        intro hsum
        have : Even (f a) := (Nat.even_add.mp hE).mpr hsum
        exact (Nat.not_even_iff_odd.mpr ha') this
      have : ¬ Even s.card := fun hc => this (ih'.mpr hc)
      have : Odd s.card := Nat.not_even_iff_odd.mp this
      exact Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr this)
    · intro hE
      have : Odd s.card := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hE)
      have : Odd (∑ i ∈ s, f i) :=
        Nat.not_even_iff_odd.mp fun he => (Nat.not_even_iff_odd.mpr this) (ih'.mp he)
      exact (Nat.even_add.mpr (iff_of_false (Nat.not_even_iff_odd.mpr ha')
        (Nat.not_even_iff_odd.mpr this)))

lemma odd_sigma_even_exp {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (he : Even k) :
    Odd (sigma 1 (p ^ k)) := by
  rw [sigma_one_apply_prime_pow hp]
  have hcard : Odd (Finset.range (k + 1)).card := by
    rw [Finset.card_range]
    have : k % 2 = 0 := Nat.even_iff.mp he
    exact Nat.odd_iff.mpr (by omega)
  have : ¬ Even (∑ i ∈ Finset.range (k + 1), p ^ i) := fun hE =>
    (Nat.not_even_iff_odd.mpr hcard) ((sum_odd_parity (fun i _ => hodd.pow)).mp hE)
  exact Nat.not_even_iff_odd.mp this

lemma even_sigma_odd_exp {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (ho : Odd k) :
    Even (sigma 1 (p ^ k)) := by
  rw [sigma_one_apply_prime_pow hp]
  have hcard : Even (Finset.range (k + 1)).card := by
    rw [Finset.card_range]
    have : k % 2 = 1 := Nat.odd_iff.mp ho
    exact Nat.even_iff.mpr (by omega)
  exact (sum_odd_parity (fun i _ => hodd.pow)).mpr hcard

lemma factorization_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hpos : ∀ p ∈ s, f p ≠ 0) :
    (∏ p ∈ s, f p).factorization 2 = ∑ p ∈ s, (f p).factorization 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hposa : f a ≠ 0 := hpos a (by simp)
    have hprod : (∏ p ∈ s, f p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => hpos p (by simp [hp])
    rw [Finset.prod_insert ha, factorization_two_mul hposa hprod,
      Finset.sum_insert ha, ih fun p hp => hpos p (by simp [hp])]

lemma v2_sigma_m {m : ℕ} (hm : 0 < m) :
    (sigma 1 m).factorization 2 =
      ∑ p ∈ m.primeFactors, (sigma 1 (p ^ m.factorization p)).factorization 2 := by
  rw [sigma_prod (ne_of_gt hm)]
  exact factorization_two_prod fun p hp => (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)).ne'

lemma odd_prime_of_mem_odd {m p : ℕ} (hodd : Odd m) (hp : p ∈ m.primeFactors) : Odd p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  exact hpp.odd_of_ne_two fun h =>
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors hp))

lemma v2_sigma_even_exp {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (he : Even k) :
    (sigma 1 (p ^ k)).factorization 2 = 0 :=
  odd_factorization_two (odd_sigma_even_exp hp hodd he)

lemma v2_sigma_m_odd_exps {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    (sigma 1 m).factorization 2 =
      ∑ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)),
        (sigma 1 (p ^ m.factorization p)).factorization 2 := by
  rw [v2_sigma_m hm]
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro p hp hnot
  have : Even (m.factorization p) :=
    Nat.not_odd_iff_even.mp (fun ho => hnot (Finset.mem_filter.mpr ⟨hp, ho⟩))
  exact v2_sigma_even_exp (Nat.prime_of_mem_primeFactors hp) (odd_prime_of_mem_odd hodd hp) this

lemma v2_ge_one_odd_exp {p k : ℕ} (hp : p.Prime) (hodd : Odd p) (ho : Odd k) :
    1 ≤ (sigma 1 (p ^ k)).factorization 2 := by
  have he : Even (sigma 1 (p ^ k)) := even_sigma_odd_exp hp hodd ho
  have hpos : sigma 1 (p ^ k) ≠ 0 :=
    (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)).ne'
  exact (Nat.prime_two.dvd_iff_one_le_factorization hpos).mp (even_iff_two_dvd.mp he)

lemma odd_ne_two {p : ℕ} (h : Odd p) : p ≠ 2 := fun hp => by
  subst hp
  exact Nat.not_odd_iff_even.mpr (by decide) h

lemma two_factorization (p : ℕ) :
    (2 : ℕ).factorization p = if p = 2 then 1 else 0 := by
  have : (2 : ℕ).factorization = Finsupp.single 2 1 := Nat.prime_two.factorization
  rw [this, Finsupp.single_apply]
  simp [eq_comm]

lemma fact_odd_eq {m p : ℕ} (hm : 0 < m) (hp : p ≠ 2) :
    (2 * m).factorization p = m.factorization p := by
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply, two_factorization]
  simp [hp]

lemma card_S_le_two {m : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hv : (sigma 1 m).factorization 2 = 2) :
    (m.primeFactors.filter (fun p => Odd (m.factorization p))).card ≤ 2 := by
  have hsum := v2_sigma_m_odd_exps hm hodd
  rw [hv] at hsum
  have hge : ∑ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), 1 ≤
      ∑ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)),
        (sigma 1 (p ^ m.factorization p)).factorization 2 :=
    Finset.sum_le_sum fun p hp => by
      have := Finset.mem_filter.mp hp
      exact v2_ge_one_odd_exp (Nat.prime_of_mem_primeFactors this.1)
        (odd_prime_of_mem_odd hodd this.1) this.2
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← hsum] at hge
  exact hge

lemma S_nonempty {m : ℕ} (hm : 0 < m) (hodd : Odd m)
    (hv : (sigma 1 m).factorization 2 = 2) :
    (m.primeFactors.filter (fun p => Odd (m.factorization p))).Nonempty := by
  by_contra h
  have hempty : m.primeFactors.filter (fun p => Odd (m.factorization p)) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp h
  have : (sigma 1 m).factorization 2 = 0 := by
    rw [v2_sigma_m_odd_exps hm hodd, hempty, Finset.sum_empty]
  omega

lemma sigma_gt_pow_three {p e : ℕ} (hp : p.Prime) (h : 3 ≤ e) :
    p ^ 3 < sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hsub : ({0, 3} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · simp; omega
  have h03 : (0 : ℕ) ≠ 3 := by decide
  have : p ^ 3 + 1 ≤ ∑ k ∈ Finset.range (e + 1), p ^ k := by
    calc
      p ^ 3 + 1 = p ^ 3 + p ^ 0 := by simp
      _ = ∑ k ∈ ({0, 3} : Finset ℕ), p ^ k := by
          rw [Finset.sum_pair h03, pow_zero, add_comm]
      _ ≤ ∑ k ∈ Finset.range (e + 1), p ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  omega

lemma geom_odd {p k : ℕ} :
    ∑ i ∈ Finset.range (2 * k + 2), p ^ i =
      (p + 1) * ∑ i ∈ Finset.range (k + 1), p ^ (2 * i) := by
  induction k with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ k ih =>
    have hlen : 2 * (k + 1) + 2 = (2 * k + 2) + 1 + 1 := by omega
    rw [hlen]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [ih]
    rw [Finset.sum_range_succ (n := k + 1)]
    ring

lemma sigma_odd_exp_split {p a : ℕ} (hp : p.Prime) (ha : Odd a) :
    sigma 1 (p ^ a) =
      (p + 1) * ∑ i ∈ Finset.range ((a + 1) / 2), p ^ (2 * i) := by
  rw [sigma_one_apply_prime_pow hp]
  have hlen : a + 1 = 2 * ((a - 1) / 2) + 2 := by
    have := Nat.odd_iff.mp ha
    omega
  have h2 : (a + 1) / 2 = (a - 1) / 2 + 1 := by
    have := Nat.odd_iff.mp ha
    omega
  rw [h2, hlen, geom_odd]

lemma T_ne_zero {p a : ℕ} (ha : Odd a) :
    ∑ i ∈ Finset.range ((a + 1) / 2), p ^ (2 * i) ≠ 0 := by
  have : 0 ∈ Finset.range ((a + 1) / 2) := by
    have := Nat.odd_iff.mp ha
    simp
    omega
  intro h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).1 h 0 this
  simp at this

lemma T_parity {p k : ℕ} (hodd : Odd p) :
    Even (∑ i ∈ Finset.range (k + 1), p ^ (2 * i)) ↔ Even (k + 1) := by
  have := sum_odd_parity (s := Finset.range (k + 1)) (f := fun i => p ^ (2 * i))
    (fun _ _ => hodd.pow)
  rwa [Finset.card_range] at this

lemma T_odd_iff_mod4 {p a : ℕ} (hodd : Odd p) (ha : Odd a) :
    Odd (∑ i ∈ Finset.range ((a + 1) / 2), p ^ (2 * i)) ↔ a % 4 = 1 := by
  have hk : (a + 1) / 2 = (a - 1) / 2 + 1 := by
    have := Nat.odd_iff.mp ha
    omega
  have hpar := T_parity (p := p) (k := (a - 1) / 2) hodd
  have ha2 : a % 2 = 1 := Nat.odd_iff.mp ha
  rw [hk]
  constructor
  · intro hOdd
    have hne : ¬ Even (∑ i ∈ Finset.range ((a - 1) / 2 + 1), p ^ (2 * i)) := fun he => by
      have : (∑ i ∈ Finset.range ((a - 1) / 2 + 1), p ^ (2 * i)) % 2 = 0 := Nat.even_iff.mp he
      have : (∑ i ∈ Finset.range ((a - 1) / 2 + 1), p ^ (2 * i)) % 2 = 1 := Nat.odd_iff.mp hOdd
      omega
    have : ¬ Even ((a - 1) / 2 + 1) := fun he => hne (hpar.mpr he)
    have : ((a - 1) / 2 + 1) % 2 = 1 := by
      have : ((a - 1) / 2 + 1) % 2 ≠ 0 := fun h0 => this (Nat.even_iff.mpr h0)
      omega
    omega
  · intro hmod
    have : ((a - 1) / 2 + 1) % 2 = 1 := by omega
    have : ¬ Even ((a - 1) / 2 + 1) := fun he => by
      have := Nat.even_iff.mp he
      omega
    have : ¬ Even (∑ i ∈ Finset.range ((a - 1) / 2 + 1), p ^ (2 * i)) :=
      fun he => this (hpar.mp he)
    exact Nat.odd_iff.mpr (by
      have : (∑ i ∈ Finset.range ((a - 1) / 2 + 1), p ^ (2 * i)) % 2 ≠ 0 :=
        fun h0 => this (Nat.even_iff.mpr h0)
      omega)

lemma v2_sigma_eq_v2_succ {p a : ℕ} (hp : p.Prime) (hodd : Odd p) (ha : Odd a)
    (hT : Odd (∑ i ∈ Finset.range ((a + 1) / 2), p ^ (2 * i))) :
    (sigma 1 (p ^ a)).factorization 2 = (p + 1).factorization 2 := by
  have hT0 := T_ne_zero (p := p) ha
  rw [sigma_odd_exp_split hp ha, factorization_two_mul (by omega) hT0,
    odd_factorization_two hT, add_zero]

lemma v2_sigma_ge_succ {p a : ℕ} (hp : p.Prime) (hodd : Odd p) (ha : Odd a)
    (hT : Even (∑ i ∈ Finset.range ((a + 1) / 2), p ^ (2 * i))) :
    (p + 1).factorization 2 + 1 ≤ (sigma 1 (p ^ a)).factorization 2 := by
  have hT0 := T_ne_zero (p := p) ha
  rw [sigma_odd_exp_split hp ha, factorization_two_mul (by omega) hT0]
  have : 1 ≤ (∑ i ∈ Finset.range ((a + 1) / 2), p ^ (2 * i)).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hT0).mp (even_iff_two_dvd.mp hT)
  omega

lemma fact2_of_exact {t k : ℕ} (ht : t ≠ 0) :
    t.factorization 2 = k ↔ 2 ^ k ∣ t ∧ ¬ 2 ^ (k + 1) ∣ t := by
  constructor
  · intro h
    exact ⟨(Nat.prime_two.pow_dvd_iff_le_factorization ht).2 (by omega), fun hd => by
      have := (Nat.prime_two.pow_dvd_iff_le_factorization ht).1 hd
      omega⟩
  · intro ⟨hd, hnd⟩
    have hle := (Nat.prime_two.pow_dvd_iff_le_factorization ht).1 hd
    have hlt : t.factorization 2 < k + 1 :=
      lt_of_not_ge fun hge => hnd ((Nat.prime_two.pow_dvd_iff_le_factorization ht).2 hge)
    omega

lemma v2_succ_mod8_1 {p : ℕ} (h : p % 8 = 1) : (p + 1).factorization 2 = 1 := by
  apply (fact2_of_exact (by omega) (k := 1)).2
  constructor
  · have : (p + 1) % 2 = 0 := by omega
    exact even_iff_two_dvd.mp (Nat.even_iff.mpr this)
  · intro h4
    have : (p + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    omega

lemma v2_succ_mod8_5 {p : ℕ} (h : p % 8 = 5) : (p + 1).factorization 2 = 1 := by
  apply (fact2_of_exact (by omega) (k := 1)).2
  constructor
  · have : (p + 1) % 2 = 0 := by omega
    exact even_iff_two_dvd.mp (Nat.even_iff.mpr this)
  · intro h4
    have : (p + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    omega

lemma v2_succ_mod8_3 {p : ℕ} (h : p % 8 = 3) : (p + 1).factorization 2 = 2 := by
  apply (fact2_of_exact (by omega) (k := 2)).2
  constructor
  · have : (p + 1) % 4 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  · intro h8
    have : (p + 1) % 8 = 0 := Nat.mod_eq_zero_of_dvd h8
    omega

lemma v2_succ_mod8_7 {p : ℕ} (h : p % 8 = 7) : 3 ≤ (p + 1).factorization 2 := by
  have : (p + 1) % 8 = 0 := by omega
  have : 2 ^ 3 ∣ p + 1 := Nat.dvd_of_mod_eq_zero this
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).1 this

lemma odd_mod8 {p : ℕ} (hp : Odd p) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have : p % 2 = 1 := Nat.odd_iff.mp hp
  have : p % 8 < 8 := Nat.mod_lt p (by norm_num)
  interval_cases h : p % 8 <;> omega

lemma v2_succ_eq_one {p : ℕ} (hp : Odd p) :
    (p + 1).factorization 2 = 1 ↔ p % 4 = 1 := by
  rcases odd_mod8 hp with h | h | h | h
  · have hv := v2_succ_mod8_1 h
    have : p % 4 = 1 := by omega
    constructor <;> intro <;> omega
  · have hv := v2_succ_mod8_3 h
    have : p % 4 = 3 := by omega
    constructor <;> intro <;> omega
  · have hv := v2_succ_mod8_5 h
    have : p % 4 = 1 := by omega
    constructor <;> intro <;> omega
  · have hv := v2_succ_mod8_7 h
    have : p % 4 = 3 := by omega
    constructor <;> intro <;> omega

lemma v2_succ_eq_two {p : ℕ} (hp : Odd p) :
    (p + 1).factorization 2 = 2 ↔ p % 8 = 3 := by
  rcases odd_mod8 hp with h | h | h | h
  · have hv := v2_succ_mod8_1 h
    constructor <;> intro <;> omega
  · have hv := v2_succ_mod8_3 h
    constructor <;> intro <;> omega
  · have hv := v2_succ_mod8_5 h
    constructor <;> intro <;> omega
  · have hv := v2_succ_mod8_7 h
    constructor <;> intro <;> omega

lemma even_succ_of_odd {p : ℕ} (hp : Odd p) : Even (p + 1) := by
  have : p % 2 = 1 := Nat.odd_iff.mp hp
  exact Nat.even_iff.mpr (by omega)

lemma v2_succ_ge_one {p : ℕ} (hp : Odd p) : 1 ≤ (p + 1).factorization 2 :=
  (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
    (even_iff_two_dvd.mp (even_succ_of_odd hp))

lemma exists_odd_exp_one {n m : ℕ} (hn : n = 2 * m) (hm : 0 < m) (hodd : Odd m)
    (heq : rad n ^ 2 = sigma 1 n)
    (hS : (m.primeFactors.filter (fun p => Odd (m.factorization p))).Nonempty) :
    ∃ p ∈ m.primeFactors, m.factorization p = 1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨p1, hp1S⟩ := hS
  have hp1 : p1 ∈ m.primeFactors := (Finset.mem_filter.mp hp1S).1
  have hpp1 := Nat.prime_of_mem_primeFactors hp1
  have hodd_e : Odd (m.factorization p1) := (Finset.mem_filter.mp hp1S).2
  have hge3 : 3 ≤ m.factorization p1 := by
    have := fact_pos hp1
    have := hc p1 hp1
    have : (m.factorization p1) % 2 = 1 := Nat.odd_iff.mp hodd_e
    omega
  have hrad : rad n ^ 2 = 4 * ∏ p ∈ m.primeFactors, p ^ 2 := by
    have : rad n ^ 2 = ∏ p ∈ n.primeFactors, p ^ 2 := rad_sq n
    rw [this, hn, primeFactors_two_mul_odd hm hodd, Finset.prod_insert]
    · have : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [this]
    · intro h
      have : 2 ∣ m := Nat.dvd_of_mem_primeFactors h
      have hm2 : m % 2 = 0 := Nat.mod_eq_zero_of_dvd this
      have hm1 : m % 2 = 1 := Nat.odd_iff.mp hodd
      omega
  have hsig : sigma 1 n =
      3 * ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
    rw [hn, sigma_two_mul_odd hm hodd, sigma_prod (ne_of_gt hm)]
  have hsplit :
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) =
        sigma 1 (p1 ^ m.factorization p1) *
          ∏ p ∈ m.primeFactors.erase p1, sigma 1 (p ^ m.factorization p) :=
    (Finset.mul_prod_erase m.primeFactors (fun p => sigma 1 (p ^ m.factorization p)) hp1).symm
  have hsplit' :
      ∏ p ∈ m.primeFactors, p ^ 2 =
        p1 ^ 2 * ∏ p ∈ m.primeFactors.erase p1, p ^ 2 :=
    (Finset.mul_prod_erase m.primeFactors (fun p => p ^ 2) hp1).symm
  have hle : ∏ p ∈ m.primeFactors.erase p1, p ^ 2 ≤
      ∏ p ∈ m.primeFactors.erase p1, sigma 1 (p ^ m.factorization p) := by
    apply Finset.prod_le_prod
    · intro p hp
      exact Nat.zero_le _
    · intro p hp
      have hpm : p ∈ m.primeFactors := Finset.mem_of_mem_erase hp
      have he2 : 2 ≤ m.factorization p := by
        have := fact_pos hpm
        have := hc p hpm
        omega
      exact (sig_ge (Nat.prime_of_mem_primeFactors hpm) he2).le
  have hlt : p1 ^ 3 < sigma 1 (p1 ^ m.factorization p1) :=
    sigma_gt_pow_three hpp1 hge3
  have hQ : 0 < ∏ p ∈ m.primeFactors.erase p1, p ^ 2 :=
    Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos 2
  have hmul : p1 ^ 3 * ∏ p ∈ m.primeFactors.erase p1, p ^ 2 <
      sigma 1 (p1 ^ m.factorization p1) *
        ∏ p ∈ m.primeFactors.erase p1, sigma 1 (p ^ m.factorization p) := by
    have h1 : p1 ^ 3 * ∏ p ∈ m.primeFactors.erase p1, p ^ 2 <
        sigma 1 (p1 ^ m.factorization p1) * ∏ p ∈ m.primeFactors.erase p1, p ^ 2 :=
      (Nat.mul_lt_mul_right hQ).mpr hlt
    have h2 : sigma 1 (p1 ^ m.factorization p1) * ∏ p ∈ m.primeFactors.erase p1, p ^ 2 ≤
        sigma 1 (p1 ^ m.factorization p1) *
          ∏ p ∈ m.primeFactors.erase p1, sigma 1 (p ^ m.factorization p) :=
      Nat.mul_le_mul_left _ hle
    exact h1.trans_le h2
  have hlower : 3 * (p1 ^ 3 * ∏ p ∈ m.primeFactors.erase p1, p ^ 2) < sigma 1 n := by
    rw [hsig, hsplit]
    exact (Nat.mul_lt_mul_left (by norm_num : 0 < 3)).mpr hmul
  have hrad' : rad n ^ 2 = 4 * (p1 ^ 2 * ∏ p ∈ m.primeFactors.erase p1, p ^ 2) := by
    rw [hrad, hsplit']
  have hcmp : 3 * (p1 ^ 3 * ∏ p ∈ m.primeFactors.erase p1, p ^ 2) <
      4 * (p1 ^ 2 * ∏ p ∈ m.primeFactors.erase p1, p ^ 2) := by
    rwa [← heq, hrad'] at hlower
  have : 3 * p1 ^ 3 < 4 * p1 ^ 2 := by
    have h' : (3 * p1 ^ 3) * ∏ p ∈ m.primeFactors.erase p1, p ^ 2 <
        (4 * p1 ^ 2) * ∏ p ∈ m.primeFactors.erase p1, p ^ 2 := by
      convert hcmp using 1 <;> ring
    exact (Nat.mul_lt_mul_right hQ).mp h'
  have : 3 * p1 < 4 := by
    have hp2 : 0 < p1 ^ 2 := pow_pos hpp1.pos 2
    have h' : 3 * p1 * p1 ^ 2 < 4 * p1 ^ 2 := by
      have : 3 * p1 ^ 3 = 3 * p1 * p1 ^ 2 := by ring
      rwa [this] at ‹3 * p1 ^ 3 < 4 * p1 ^ 2›
    exact (Nat.mul_lt_mul_right hp2).mp h'
  have hp1ge : 3 ≤ p1 := by
    have : 2 ≤ p1 := hpp1.two_le
    have : p1 ≠ 2 := odd_ne_two (odd_prime_of_mem_odd hodd hp1)
    omega
  omega

lemma mem_S_of_exp_one {m p : ℕ} (hp : p ∈ m.primeFactors)
    (he : m.factorization p = 1) :
    p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)) :=
  Finset.mem_filter.mpr ⟨hp, by rw [he]; decide⟩

lemma mem_odd_part {n m q : ℕ} (hn : n = 2 * m) (hm : 0 < m) (hodd : Odd m)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) : q ∈ m.primeFactors := by
  rw [hn, primeFactors_two_mul_odd hm hodd] at hq
  exact (Finset.mem_insert.mp hq).resolve_left hq2

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H1_R1.H1 := by
  intro hshape1 hshape2 n hn h4 hsq heq hstruct
  set m := n / 2 with hmdef
  have n2 : n = 2 * m := by rw [hmdef]; exact n_eq_two_mul h4
  have hm : 0 < m := by rw [hmdef]; exact pos_half hn h4
  have hodd : Odd m := by rw [hmdef]; exact odd_of_mod4 h4
  have heq4 : 4 * (rad m) ^ 2 = 3 * sigma 1 m := by
    exact eq_four hn h4 heq
  have hv : (sigma 1 m).factorization 2 = 2 := v2_sigma_of_eq hm hodd heq4
  have hSne := S_nonempty hm hodd hv
  have hScard := card_S_le_two hm hodd hv
  obtain ⟨p0, hp0, he0⟩ := exists_odd_exp_one n2 hm hodd heq hSne
  have hp0S := mem_S_of_exp_one hp0 he0
  have hpp0 := Nat.prime_of_mem_primeFactors hp0
  have hp0odd := odd_prime_of_mem_odd hodd hp0
  have hp0ne2 : p0 ≠ 2 := odd_ne_two hp0odd
  have hcard : (m.primeFactors.filter (fun p => Odd (m.factorization p))).card = 1 ∨
      (m.primeFactors.filter (fun p => Odd (m.factorization p))).card = 2 := by
    have hpos : 0 < (m.primeFactors.filter (fun p => Odd (m.factorization p))).card :=
      Finset.card_pos.mpr hSne
    omega
  rcases hcard with hc1 | hc2
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc1
    have : p0 = q := Finset.mem_singleton.mp (hq ▸ hp0S)
    subst this
    have hv2p : (p0 + 1).factorization 2 = 2 := by
      have hsum := v2_sigma_m_odd_exps hm hodd
      rw [hv, hq, Finset.sum_singleton, he0, sig_one hpp0] at hsum
      exact hsum.symm
    have hmod : p0 % 8 = 3 := (v2_succ_eq_two hp0odd).mp hv2p
    refine hshape1 n hn h4 hsq heq hstruct ⟨p0, hpp0, hmod, ?_, ?_⟩
    · rw [n2, fact_odd_eq hm hp0ne2, he0]
    · intro r hr hr2 hrp
      have hrm : r ∈ m.primeFactors := mem_odd_part n2 hm hodd hr hr2
      have hre : n.factorization r = m.factorization r := by
        rw [n2, fact_odd_eq hm hr2]
      rw [hre]
      by_contra hoddq
      rw [Nat.not_even_iff_odd] at hoddq
      have : r ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)) :=
        Finset.mem_filter.mpr ⟨hrm, hoddq⟩
      rw [hq, Finset.mem_singleton] at this
      exact hrp this
  · obtain ⟨a, b, hab, hSeq⟩ := Finset.card_eq_two.mp hc2
    have hp0ab : p0 = a ∨ p0 = b := by
      have := hp0S
      rw [hSeq] at this
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    obtain ⟨q, hqS, hqp⟩ : ∃ q, q ∈ m.primeFactors.filter
        (fun p => Odd (m.factorization p)) ∧ q ≠ p0 := by
      rcases hp0ab with rfl | rfl
      · exact ⟨b, by simp [hSeq, hab], hab.symm⟩
      · exact ⟨a, by simp [hSeq], hab⟩
    have hqmem : q ∈ m.primeFactors := (Finset.mem_filter.mp hqS).1
    have hqodd_e : Odd (m.factorization q) := (Finset.mem_filter.mp hqS).2
    have hpq := Nat.prime_of_mem_primeFactors hqmem
    have hqodd := odd_prime_of_mem_odd hodd hqmem
    have hqne2 : q ≠ 2 := odd_ne_two hqodd
    have hS : m.primeFactors.filter (fun p => Odd (m.factorization p)) = {p0, q} := by
      have hqab : q = a ∨ q = b := by
        have := hqS
        rw [hSeq] at this
        simpa only [Finset.mem_insert, Finset.mem_singleton] using this
      ext r
      simp only [hSeq, Finset.mem_insert, Finset.mem_singleton]
      rcases hp0ab with hp0a | hp0b <;> rcases hqab with hqa | hqb
      · exact (hqp (hqa.trans hp0a.symm)).elim
      · subst hp0a; subst hqb; tauto
      · subst hp0b; subst hqa; tauto
      · exact (hqp (hqb.trans hp0b.symm)).elim
    have hsum : (p0 + 1).factorization 2 +
        (sigma 1 (q ^ m.factorization q)).factorization 2 = 2 := by
      have := v2_sigma_m_odd_exps hm hodd
      rw [hv, hS, Finset.sum_pair (Ne.symm hqp), he0, sig_one hpp0] at this
      exact this.symm
    have hge1 : 1 ≤ (sigma 1 (q ^ m.factorization q)).factorization 2 :=
      v2_ge_one_odd_exp hpq hqodd hqodd_e
    have hv2p0 : (p0 + 1).factorization 2 = 1 := by
      have := v2_succ_ge_one hp0odd
      omega
    have hv2q : (sigma 1 (q ^ m.factorization q)).factorization 2 = 1 := by omega
    have hmodp : p0 % 4 = 1 := (v2_succ_eq_one hp0odd).mp hv2p0
    have hT : Odd (∑ i ∈ Finset.range ((m.factorization q + 1) / 2),
        q ^ (2 * i)) := by
      by_contra hE
      rw [Nat.not_odd_iff_even] at hE
      have := v2_sigma_ge_succ hpq hqodd hqodd_e hE
      have := v2_succ_ge_one hqodd
      omega
    have hmodq : q % 4 = 1 := by
      have : (sigma 1 (q ^ m.factorization q)).factorization 2 =
          (q + 1).factorization 2 := v2_sigma_eq_v2_succ hpq hqodd hqodd_e hT
      exact (v2_succ_eq_one hqodd).mp (this ▸ hv2q)
    have hexp : m.factorization q % 4 = 1 := (T_odd_iff_mod4 hqodd hqodd_e).mp hT
    refine hshape2 n hn h4 hsq heq hstruct
      ⟨p0, q, hpp0, hpq, hqp.symm, hmodp, hmodq, ?_, ?_, ?_⟩
    · rw [n2, fact_odd_eq hm hp0ne2, he0]
    · rw [n2, fact_odd_eq hm hqne2, hexp]
    · intro r hr hr2 hrp hrq
      have hrm : r ∈ m.primeFactors := mem_odd_part n2 hm hodd hr hr2
      have hre : n.factorization r = m.factorization r := by
        rw [n2, fact_odd_eq hm hr2]
      rw [hre]
      by_contra hoddq
      rw [Nat.not_even_iff_odd] at hoddq
      have : r ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)) :=
        Finset.mem_filter.mpr ⟨hrm, hoddq⟩
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction

end OMA.R_oeis_a338790_R1_H1_R1_H1_R1
