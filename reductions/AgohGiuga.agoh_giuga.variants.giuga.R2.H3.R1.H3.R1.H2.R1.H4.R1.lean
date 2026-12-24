import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reduction of Agoh-Giuga step R2.H3.R1.H3.R1.H2.R1.H4

Splits `AgohGiuga.agoh_giuga.variants.giuga.R2.H3.R1.H3.R1.H2.R1.H4` into 4 strengthened subcases
along `(p * q < 2 * m * L vs 2 * m * L ≤ p * q) × (5 ∣ L vs ¬ (5 ∣ L))`, proving divisor-count and
prime-size bounds `n.primeFactors.card - 2 ≤ L.divisors.card` and `r ≤ 2 * L + 1`, CRT uniqueness
when `p * q < 2 * m * L`, and `4 * L < p ∧ A * L < q ∧ 2 * m * L < q ^ 2` when `2 * m * L ≤ p * q`.
-/

open scoped BigOperators

private lemma cofactor_pf_eq {n p q : ℕ} (hsqf : Squarefree n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p < q) :
    (n / (p * q)).primeFactors = (n.primeFactors.erase q).erase p ∧ p * q ∣ n := by
  have hn0 : n ≠ 0 := hsqf.ne_zero
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hq_pr := Nat.prime_of_mem_primeFactors hq
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hq_dvd := Nat.dvd_of_mem_primeFactors hq
  have hcop_pq : Nat.Coprime p q :=
    (hp_pr.coprime_iff_not_dvd).mpr fun hd =>
      hpq.ne ((hq_pr.eq_one_or_self_of_dvd p hd).resolve_left hp_pr.ne_one)
  have hpq_dvd : p * q ∣ n := hcop_pq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  set m := n / (p * q)
  have hmul : m * (p * q) = n := Nat.div_mul_cancel hpq_dvd
  have hm0 : m ≠ 0 := fun h => hn0 (by rw [← hmul, h, zero_mul])
  have hcop_mp : Nat.Coprime m p := by
    refine (hp_pr.coprime_iff_not_dvd).mpr (fun hd => ?_) |>.symm
    have hpp : p * p ∣ n := by
      obtain ⟨k, hk⟩ := hd
      exact ⟨k * q, by rw [← hmul, hk]; ring⟩
    exact hp_pr.ne_one (Nat.isUnit_iff.mp (hsqf p hpp))
  have hcop_mq : Nat.Coprime m q := by
    refine (hq_pr.coprime_iff_not_dvd).mpr (fun hd => ?_) |>.symm
    have hqq : q * q ∣ n := by
      obtain ⟨k, hk⟩ := hd
      exact ⟨k * p, by rw [← hmul, hk]; ring⟩
    exact hq_pr.ne_one (Nat.isUnit_iff.mp (hsqf q hqq))
  have hp_not_m : p ∉ m.primeFactors := fun h =>
    (hp_pr.coprime_iff_not_dvd.mp hcop_mp.symm) (Nat.dvd_of_mem_primeFactors h)
  have hq_not_m : q ∉ m.primeFactors := fun h =>
    (hq_pr.coprime_iff_not_dvd.mp hcop_mq.symm) (Nat.dvd_of_mem_primeFactors h)
  have hpf_n : n.primeFactors = insert q (insert p m.primeFactors) := by
    rw [← hmul, Nat.primeFactors_mul hm0 (mul_ne_zero hp_pr.ne_zero hq_pr.ne_zero),
      Nat.primeFactors_mul hp_pr.ne_zero hq_pr.ne_zero, hp_pr.primeFactors, hq_pr.primeFactors]
    ext r; simp [or_left_comm]
  refine ⟨?_, hpq_dvd⟩
  ext r
  rw [hpf_n]
  simp only [Finset.mem_erase, Finset.mem_insert]
  constructor
  · intro hr
    exact ⟨fun h => hp_not_m (h ▸ hr), fun h => hq_not_m (h ▸ hr), Or.inr (Or.inr hr)⟩
  · rintro ⟨hrp, hrq, rfl | rfl | hr⟩
    · exact absurd rfl hrq
    · exact absurd rfl hrp
    · exact hr

private lemma exists_mem_dvd_of_prime_dvd_lcm {s : Finset ℕ} {f : ℕ → ℕ} {p : ℕ}
    (hp : p.Prime) (h : p ∣ s.lcm f) : ∃ r ∈ s, p ∣ f r := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at h
    exact absurd h hp.not_dvd_one
  | @insert a t ha ih =>
    rw [Finset.lcm_insert] at h
    change p ∣ (f a).lcm (t.lcm f) at h
    have hdiv : p ∣ f a ∨ p ∣ t.lcm f := by
      by_cases hfa : f a = 0
      · left; simp [hfa]
      · by_cases htl : t.lcm f = 0
        · right; simp [htl]
        · have hv := Nat.Prime.pow_dvd_iff_le_factorization (k := 1) hp (Nat.lcm_ne_zero hfa htl)
          have hle := hv.mp (by simpa using h)
          rw [Nat.factorization_lcm hfa htl, Finsupp.sup_apply] at hle
          rcases le_sup_iff.mp hle with h1 | h2
          · left; simpa using (Nat.Prime.pow_dvd_iff_le_factorization (k := 1) hp hfa).mpr h1
          · right; simpa using (Nat.Prime.pow_dvd_iff_le_factorization (k := 1) hp htl).mpr h2
    rcases hdiv with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨r, hr, hdr⟩ := ih h2
      exact ⟨r, Finset.mem_insert_of_mem hr, hdr⟩

private lemma crt_unique_pair {m A L p q p' q' : ℕ}
    (hcop_Am : Nat.Coprime A m) (hcop_m2L : Nat.Coprime m (2 * L))
    (hpq : p < q) (hpq' : p' < q')
    (hbal : A * (p * q) + 1 = m * (p + q)) (hbal' : A * (p' * q') + 1 = m * (p' + q'))
    (hL : 2 * L ∣ m * (p * q) - 1) (hL' : 2 * L ∣ m * (p' * q') - 1)
    (hlt : p * q < 2 * m * L) (hlt' : p' * q' < 2 * m * L)
    (hm1 : 1 ≤ m * (p * q)) (hm1' : 1 ≤ m * (p' * q')) :
    p' = p ∧ q' = q := by
  have hm_dvd : (m : ℤ) ∣ (p' * q' : ℤ) - (p * q : ℤ) := by
    have h1 : (m : ℤ) ∣ (A : ℤ) * ((p' * q' : ℤ) - (p * q : ℤ)) := by
      refine ⟨(p' + q' : ℤ) - (p + q : ℤ), ?_⟩
      have hb1 : (A : ℤ) * (p * q : ℤ) + 1 = (m : ℤ) * (p + q : ℤ) := by exact_mod_cast hbal
      have hb2 : (A : ℤ) * (p' * q' : ℤ) + 1 = (m : ℤ) * (p' + q' : ℤ) := by exact_mod_cast hbal'
      linarith
    have hcopZ : IsCoprime (m : ℤ) (A : ℤ) := hcop_Am.symm.isCoprime
    exact hcopZ.dvd_of_dvd_mul_left h1
  have h2L_dvd : (2 * L : ℤ) ∣ (p' * q' : ℤ) - (p * q : ℤ) := by
    have h1 : (2 * L : ℤ) ∣ (m : ℤ) * ((p' * q' : ℤ) - (p * q : ℤ)) := by
      obtain ⟨u, hu⟩ := hL
      obtain ⟨v, hv⟩ := hL'
      refine ⟨(v : ℤ) - (u : ℤ), ?_⟩
      have huZ : (m : ℤ) * (p * q : ℤ) - 1 = (2 * L : ℤ) * (u : ℤ) := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hu
        rw [Nat.cast_sub hm1] at this; push_cast at this; exact this
      have hvZ : (m : ℤ) * (p' * q' : ℤ) - 1 = (2 * L : ℤ) * (v : ℤ) := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hv
        rw [Nat.cast_sub hm1'] at this; push_cast at this; exact this
      linarith
    have hcopZ : IsCoprime (2 * L : ℤ) (m : ℤ) := hcop_m2L.symm.isCoprime
    exact hcopZ.dvd_of_dvd_mul_left h1
  have hboth : (2 * m * L : ℤ) ∣ (p' * q' : ℤ) - (p * q : ℤ) := by
    have hcopZ : IsCoprime (m : ℤ) (2 * L : ℤ) := hcop_m2L.isCoprime
    have hd := hcopZ.mul_dvd hm_dvd h2L_dvd
    simpa [mul_assoc, mul_left_comm] using hd
  have hprod_eq : p' * q' = p * q := by
    obtain ⟨k, hk⟩ := hboth
    have hltZ : (p * q : ℤ) < (2 * m * L : ℤ) := by exact_mod_cast hlt
    have hltZ' : (p' * q' : ℤ) < (2 * m * L : ℤ) := by exact_mod_cast hlt'
    have hpq_nn : (0 : ℤ) ≤ (p * q : ℤ) := by positivity
    have hpq'_nn : (0 : ℤ) ≤ (p' * q' : ℤ) := by positivity
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    have : (p' * q' : ℤ) = (p * q : ℤ) := by linarith
    exact_mod_cast this
  have hsum_eq : p' + q' = p + q := by
    have hm0 : 0 < m := by
      by_contra! h; have : m = 0 := by omega
      simp [this] at hm1
    have hmul : m * (p' + q') = m * (p + q) := by
      rw [← hbal', ← hbal, hprod_eq]
    exact Nat.eq_of_mul_eq_mul_left hm0 hmul
  have hdiff_sq : ((q' : ℤ) - (p' : ℤ)) ^ 2 = ((q : ℤ) - (p : ℤ)) ^ 2 := by
    have hs : (p' : ℤ) + (q' : ℤ) = (p : ℤ) + (q : ℤ) := by exact_mod_cast hsum_eq
    have hp' : (p' : ℤ) * (q' : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hprod_eq
    nlinarith
  have hdiff : (q' : ℤ) - (p' : ℤ) = (q : ℤ) - (p : ℤ) := by
    have h1 : 0 < (q' : ℤ) - (p' : ℤ) := by omega
    have h2 : 0 < (q : ℤ) - (p : ℤ) := by omega
    nlinarith
  have hs : (p' : ℤ) + (q' : ℤ) = (p : ℤ) + (q : ℤ) := by exact_mod_cast hsum_eq
  exact ⟨by omega, by omega⟩

private lemma card_m_le_L_divisors {m L : ℕ} (hm_odd : Odd m) (hL0 : L ≠ 0)
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) :
    m.primeFactors.card ≤ L.divisors.card ∧ ∀ r ∈ m.primeFactors, r ≤ 2 * L + 1 := by
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL0
  have hle : ∀ r ∈ m.primeFactors, r ≤ 2 * L + 1 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hro : Odd r := hrp.odd_of_ne_two (by
      intro h; subst h; obtain ⟨a, ha⟩ := hm_odd; obtain ⟨b, hb⟩ := hrd; omega)
    have hdvd : (r - 1) / 2 ∣ L := by rw [hL]; exact Finset.dvd_lcm hr
    have h1 := Nat.le_of_dvd hLpos hdvd
    obtain ⟨k, hk⟩ := hro
    omega
  refine ⟨?_, hle⟩
  refine Finset.card_le_card_of_injOn (fun r => (r - 1) / 2) ?_ ?_
  · intro r hr
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨by rw [hL]; exact Finset.dvd_lcm hr, hL0⟩
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe] at hr1 hr2
    dsimp only at heq
    have h1o : Odd r1 := (Nat.prime_of_mem_primeFactors hr1).odd_of_ne_two (by
      intro h; subst h; obtain ⟨a, ha⟩ := hm_odd; obtain ⟨b, hb⟩ := Nat.dvd_of_mem_primeFactors hr1; omega)
    have h2o : Odd r2 := (Nat.prime_of_mem_primeFactors hr2).odd_of_ne_two (by
      intro h; subst h; obtain ⟨a, ha⟩ := hm_odd; obtain ⟨b, hb⟩ := Nat.dvd_of_mem_primeFactors hr2; omega)
    obtain ⟨k1, hk1⟩ := h1o
    obtain ⟨k2, hk2⟩ := h2o
    omega

private lemma of_five_dvd_L {n m L : ℕ} (hn0 : n ≠ 0)
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) (hL2 : 2 * L ∣ n - 1)
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hmod4 : ∀ r ∈ n.primeFactors, r % 4 = 3)
    (h5L : 5 ∣ L) : n % 5 = 1 ∧ ¬ (5 ∣ n) ∧ ∃ r ∈ m.primeFactors, r % 20 = 11 := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have h5n1 : 5 ∣ n - 1 := dvd_trans h5L (dvd_trans (dvd_mul_left L 2) hL2)
  have hn5 : n % 5 = 1 := by obtain ⟨t, ht⟩ := h5n1; omega
  have hnot5n : ¬ (5 ∣ n) := by omega
  have h5lcm : 5 ∣ m.primeFactors.lcm (fun r => (r - 1) / 2) := by rwa [← hL]
  obtain ⟨r, hrm, h5r⟩ := exists_mem_dvd_of_prime_dvd_lcm (by decide : Nat.Prime 5) h5lcm
  have hr20 : r % 20 = 11 := by
    obtain ⟨t, ht⟩ := h5r
    have h4 := hmod4 r (hm_sub hrm)
    omega
  exact ⟨hn5, hnot5n, r, hrm, hr20⟩

private lemma of_not_five_dvd_L {n m L : ℕ}
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hmod4 : ∀ r ∈ n.primeFactors, r % 4 = 3)
    (hnot5L : ¬ (5 ∣ L)) : ∀ r ∈ m.primeFactors, r % 5 ≠ 1 := by
  intro r hrm h5
  apply hnot5L
  rw [hL]
  have h5r : 5 ∣ (r - 1) / 2 := by
    have h4 := hmod4 r (hm_sub hrm)
    exact ⟨(r - 1) / 10, by omega⟩
  exact dvd_trans h5r (Finset.dvd_lcm hrm)

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 11 →
    n.primeFactors.card % 8 = 5 → 10 ^ 2600000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k p q m D A L : ℕ,
      12 ≤ k ∧ k % 8 = 4 ∧ (∑ r ∈ n.primeFactors, r) % 24 = (k + n) % 24 ∧
      n.primeFactors.card % 3 = (2 * k + 1) % 3 ∧
      ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      m % 12 = 11 ∧ A % 24 = 1 ∧
      16 ∣ m ^ 2 - A ∧ ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      2000000000 ≤ L.primeFactors.card ∧
      n.primeFactors.card - 2 ≤ L.divisors.card ∧ (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      5 ∣ L ∧ n % 60 = 11 ∧ ¬ (5 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ p * q < 2 * m * L ∧ (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') → 2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 11 →
    n.primeFactors.card % 8 = 5 → 10 ^ 2600000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k p q m D A L : ℕ,
      12 ≤ k ∧ k % 8 = 4 ∧ (∑ r ∈ n.primeFactors, r) % 24 = (k + n) % 24 ∧
      n.primeFactors.card % 3 = (2 * k + 1) % 3 ∧
      ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      m % 12 = 11 ∧ A % 24 = 1 ∧
      16 ∣ m ^ 2 - A ∧ ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      2000000000 ≤ L.primeFactors.card ∧
      n.primeFactors.card - 2 ≤ L.divisors.card ∧ (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      ¬ (5 ∣ L) ∧ (∀ r ∈ m.primeFactors, r % 5 ≠ 1) ∧ p * q < 2 * m * L ∧ (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') → 2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 11 →
    n.primeFactors.card % 8 = 5 → 10 ^ 2600000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k p q m D A L : ℕ,
      12 ≤ k ∧ k % 8 = 4 ∧ (∑ r ∈ n.primeFactors, r) % 24 = (k + n) % 24 ∧
      n.primeFactors.card % 3 = (2 * k + 1) % 3 ∧
      ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      m % 12 = 11 ∧ A % 24 = 1 ∧
      16 ∣ m ^ 2 - A ∧ ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      2000000000 ≤ L.primeFactors.card ∧
      n.primeFactors.card - 2 ≤ L.divisors.card ∧ (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      5 ∣ L ∧ n % 60 = 11 ∧ ¬ (5 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ 2 * m * L ≤ p * q ∧ 4 * L < p ∧ A * L < q ∧ 2 * m * L < q ^ 2) →
    False

def H4 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 12 = 11 →
    n.primeFactors.card % 8 = 5 → 10 ^ 2600000000 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p % 12 = 11) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k p q m D A L : ℕ,
      12 ≤ k ∧ k % 8 = 4 ∧ (∑ r ∈ n.primeFactors, r) % 24 = (k + n) % 24 ∧
      n.primeFactors.card % 3 = (2 * k + 1) % 3 ∧
      ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      m % 12 = 11 ∧ A % 24 = 1 ∧
      16 ∣ m ^ 2 - A ∧ ((m % 8 = 7 ∧ A % 48 = 1) ∨ (m % 8 = 3 ∧ A % 48 = 25)) ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * q < m ∧ 8 * p < 3 * A ^ 2 ∧ 8 * m < 3 * A ^ 3 ∧
      32 * n < A ^ 8 ∧ 3 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧
      2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
      (L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3)) ∧
      10 ^ n.primeFactors.card < n ∧ 10 ^ L.primeFactors.card < L ∧
      4 * ((k : ℚ) - 1 / (p : ℚ) - 1 / (q : ℚ)) < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
      2000000000 ≤ L.primeFactors.card ∧
      n.primeFactors.card - 2 ≤ L.divisors.card ∧ (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      ¬ (5 ∣ L) ∧ (∀ r ∈ m.primeFactors, r % 5 ≠ 1) ∧ 2 * m * L ≤ p * q ∧ 4 * L < p ∧ A * L < q ∧ 2 * m * L < q ^ 2) →
    False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1.H4]
  intro n hc hsqf hodd h3n hn12 hcard8 hcardlo hprimes hdvd hnodiv hex
  obtain ⟨k, p, q, m, D, A, L, hk12, hk8, hsum24, hcard3, hsumk, hp, hq, hpq, hmax, hm, hD, hA, hL, hbal, hDA, hm12, hA24, _hu4, _hv4, h16, hmod48, hcop_Am, hcop_m2L, hmAp, hAp2m, h2mAq, hprod_eq, hq1, hp1, h2qm, h8p, h8m, h32n, h3A, hL2, hnot2, hL3, hLint, h10n, h10L, hsumL, hLcard⟩ := hex
  have hpf_pair := cofactor_pf_eq hsqf hp hq hpq
  have hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p := hm ▸ hpf_pair.1
  have hpq_dvd : p * q ∣ n := hpf_pair.2
  have hm_mul : m * (p * q) = n := hm ▸ Nat.div_mul_cancel hpq_dvd
  have hm_sub : m.primeFactors ⊆ n.primeFactors := fun r hr => by
    rw [hm_pf_eq] at hr; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hm_card : m.primeFactors.card = n.primeFactors.card - 2 := by
    rw [hm_pf_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.ne, hp⟩),
      Finset.card_erase_of_mem hq]
    clear hcardlo; omega
  have hm_odd : Odd m := (Nat.odd_mul.mp (hm_mul.symm ▸ hodd)).1
  have hL0 : L ≠ 0 := fun h0 => hnot2 (by rw [h0]; exact dvd_zero 2)
  obtain ⟨hcard_div, hr_le⟩ := card_m_le_L_divisors hm_odd hL0 hL
  have hPdiv : n.primeFactors.card - 2 ≤ L.divisors.card := by rwa [← hm_card]
  have hmod4 : ∀ r ∈ n.primeFactors, r % 4 = 3 := by intro r hr; have := hprimes r hr; clear hcardlo; omega
  have hm1 : 1 ≤ m * (p * q) := by rw [hm_mul]; exact Nat.pos_of_ne_zero hsqf.ne_zero
  by_cases hlt : p * q < 2 * m * L
  · have hcrt : ∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
        2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q := by
      intro p' q' hpq' hbal' hL' hlt'
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hsqf.ne_zero (by rw [← hm_mul, h0, zero_mul])
      have hm1' : 1 ≤ m * (p' * q') := by
        by_contra! h0
        have hpq0 : p' * q' = 0 := by
          rcases Nat.eq_zero_or_pos (p' * q') with h | h
          · exact h
          · exfalso; have := Nat.mul_pos hm_pos h; clear hcardlo; omega
        rw [hpq0, mul_zero, zero_add] at hbal'
        have hle1 : m ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨p' + q', hbal'⟩
        have h2q : 2 * q < m := h2qm
        have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
        clear hcardlo; omega
      exact crt_unique_pair hcop_Am hcop_m2L hpq hpq' hbal hbal' (by rwa [hm_mul]) hL' hlt hlt' hm1 hm1'
    by_cases h5L : 5 ∣ L
    · obtain ⟨hn5, hnot5n, hex20⟩ := of_five_dvd_L hsqf.ne_zero hL hL2 hm_sub hmod4 h5L
      have hn60 : n % 60 = 11 := by clear hcardlo; omega
      have hex5m : ∃ r ∈ m.primeFactors, r % 60 = 11 := by
        obtain ⟨r, hrm, hr20⟩ := hex20
        have hr12 := hprimes r (hm_sub hrm)
        exact ⟨r, hrm, by clear hcardlo; omega⟩
      exact h1 n hc hsqf hodd h3n hn12 hcard8 hcardlo hprimes hdvd hnodiv ⟨k, p, q, m, D, A, L, hk12, hk8, hsum24, hcard3, hsumk, hp, hq, hpq, hmax, hm, hD, hA, hL, hbal, hDA, hm12, hA24, h16, hmod48, hcop_Am, hcop_m2L, hmAp, hAp2m, h2mAq, hprod_eq, hq1, hp1, h2qm, h8p, h8m, h32n, h3A, hL2, hnot2, hL3, hLint, h10n, h10L, hsumL, hLcard, hPdiv, hr_le, h5L, hn60, hnot5n, hex5m, hlt, hcrt⟩
    · have hno5m := of_not_five_dvd_L hL hm_sub hmod4 h5L
      exact h2 n hc hsqf hodd h3n hn12 hcard8 hcardlo hprimes hdvd hnodiv ⟨k, p, q, m, D, A, L, hk12, hk8, hsum24, hcard3, hsumk, hp, hq, hpq, hmax, hm, hD, hA, hL, hbal, hDA, hm12, hA24, h16, hmod48, hcop_Am, hcop_m2L, hmAp, hAp2m, h2mAq, hprod_eq, hq1, hp1, h2qm, h8p, h8m, h32n, h3A, hL2, hnot2, hL3, hLint, h10n, h10L, hsumL, hLcard, hPdiv, hr_le, h5L, hno5m, hlt, hcrt⟩
  · have hge : 2 * m * L ≤ p * q := Nat.le_of_not_lt hlt
    have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    have hq_pos : 0 < q := (Nat.prime_of_mem_primeFactors hq).pos
    have h4Lp : 4 * L < p := by
      have h1 : 4 * q * L < 2 * m * L := by
        have := Nat.mul_lt_mul_of_pos_right h2qm (Nat.pos_of_ne_zero hL0)
        nlinarith only [this]
      have h2 : q * (4 * L) < q * p := by nlinarith only [h1, hge]
      exact (Nat.mul_lt_mul_left hq_pos).mp h2
    have hALq : A * L < q := by
      have h1 : A * p * L < 2 * m * L := Nat.mul_lt_mul_of_pos_right hAp2m (Nat.pos_of_ne_zero hL0)
      have h2 : p * (A * L) < p * q := by nlinarith only [h1, hge]
      exact (Nat.mul_lt_mul_left hp_pos).mp h2
    have h2mLq2 : 2 * m * L < q ^ 2 := by
      have h1 : p * q < q * q := Nat.mul_lt_mul_of_pos_right hpq hq_pos
      nlinarith only [hge, h1]
    by_cases h5L : 5 ∣ L
    · obtain ⟨hn5, hnot5n, hex20⟩ := of_five_dvd_L hsqf.ne_zero hL hL2 hm_sub hmod4 h5L
      have hn60 : n % 60 = 11 := by clear hcardlo; omega
      have hex5m : ∃ r ∈ m.primeFactors, r % 60 = 11 := by
        obtain ⟨r, hrm, hr20⟩ := hex20
        have hr12 := hprimes r (hm_sub hrm)
        exact ⟨r, hrm, by clear hcardlo; omega⟩
      exact h3 n hc hsqf hodd h3n hn12 hcard8 hcardlo hprimes hdvd hnodiv ⟨k, p, q, m, D, A, L, hk12, hk8, hsum24, hcard3, hsumk, hp, hq, hpq, hmax, hm, hD, hA, hL, hbal, hDA, hm12, hA24, h16, hmod48, hcop_Am, hcop_m2L, hmAp, hAp2m, h2mAq, hprod_eq, hq1, hp1, h2qm, h8p, h8m, h32n, h3A, hL2, hnot2, hL3, hLint, h10n, h10L, hsumL, hLcard, hPdiv, hr_le, h5L, hn60, hnot5n, hex5m, hge, h4Lp, hALq, h2mLq2⟩
    · have hno5m := of_not_five_dvd_L hL hm_sub hmod4 h5L
      exact h4 n hc hsqf hodd h3n hn12 hcard8 hcardlo hprimes hdvd hnodiv ⟨k, p, q, m, D, A, L, hk12, hk8, hsum24, hcard3, hsumk, hp, hq, hpq, hmax, hm, hD, hA, hL, hbal, hDA, hm12, hA24, h16, hmod48, hcop_Am, hcop_m2L, hmAp, hAp2m, h2mAq, hprod_eq, hq1, hp1, h2qm, h8p, h8m, h32n, h3A, hL2, hnot2, hL3, hLint, h10n, h10L, hsumL, hLcard, hPdiv, hr_le, h5L, hno5m, hge, h4Lp, hALq, h2mLq2⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H3_R1_H2_R1_H4_R1
