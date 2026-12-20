import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H2_R1

/-!
# Two-largest-primes hyperbolic cofactor, LCM, and CRT reduction of R1.H3.R1.H2.R1.H2.R1.H2

Reduction `AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R1.H2.R1.H2.R1.H2.R1`.

Extracts the two largest prime factors `p < q` of `n`, cofactor `m = n / (p * q)`,
`D = ∑ r ∈ m.primeFactors, m / r`, `A = m - D % m`, and `Lm = m.primeFactors.lcm (fun r => (r - 1) / 2)`,
establishing the hyperbolic balance `A * (p * q) + 1 = m * (p + q)`, `D + A = k * m`,
`(A * p - m) * (A * q - m) = m ^ 2 - A`, coprimality, divisor bounds, and splitting
4 ways along `(p * q < 2 * m * Lm vs 2 * m * Lm ≤ p * q) × (5 ∣ Lm vs ¬ (5 ∣ Lm))`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators Nat

def H1 : Prop :=
  ∀ n : ℕ, n.Composite → Odd n → Squarefree n →
    (∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1) →
    ∀ k : ℕ, 3 ≤ k → (∑ r ∈ n.primeFactors, n / r) = n * k + 1 →
    let L := n.primeFactors.lcm (fun r => r - 1)
    L ∣ n - 1 → n.Coprime L → 0 < L → 2 ∣ L →
    n.primeFactors.card % 2 = (k + 1) % 2 → n.primeFactors.card ≤ (L / 2).divisors.card →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1)) →
    3 ∣ n → ¬ 4 ∣ L → ¬ 3 ∣ L → Even k → 4 ≤ k → Odd n.primeFactors.card → Odd (L / 2) →
    (∀ r ∈ n.primeFactors, r = 3 ∨ r % 12 = 11) →
    n % 4 = 3 → n.primeFactors.card % 4 = (k + 1) % 4 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    3417 ≤ n.primeFactors.card →
    (∃ p q m D A Lm : ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      Lm = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * Lm) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * Lm ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ Lm.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * Lm + 1) ∧
      5 ∣ Lm ∧ n % 10 = 1 ∧ ¬ (5 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 10 = 1) ∧
      p * q < 2 * m * Lm ∧
      (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
        2 * Lm ∣ m * (p' * q') - 1 → p' * q' < 2 * m * Lm → p' = p ∧ q' = q)) →
    False

def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Odd n → Squarefree n →
    (∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1) →
    ∀ k : ℕ, 3 ≤ k → (∑ r ∈ n.primeFactors, n / r) = n * k + 1 →
    let L := n.primeFactors.lcm (fun r => r - 1)
    L ∣ n - 1 → n.Coprime L → 0 < L → 2 ∣ L →
    n.primeFactors.card % 2 = (k + 1) % 2 → n.primeFactors.card ≤ (L / 2).divisors.card →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1)) →
    3 ∣ n → ¬ 4 ∣ L → ¬ 3 ∣ L → Even k → 4 ≤ k → Odd n.primeFactors.card → Odd (L / 2) →
    (∀ r ∈ n.primeFactors, r = 3 ∨ r % 12 = 11) →
    n % 4 = 3 → n.primeFactors.card % 4 = (k + 1) % 4 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    3417 ≤ n.primeFactors.card →
    (∃ p q m D A Lm : ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      Lm = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * Lm) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * Lm ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ Lm.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * Lm + 1) ∧
      ¬ (5 ∣ Lm) ∧ (∀ r ∈ m.primeFactors, r % 5 ≠ 1) ∧
      p * q < 2 * m * Lm ∧
      (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
        2 * Lm ∣ m * (p' * q') - 1 → p' * q' < 2 * m * Lm → p' = p ∧ q' = q)) →
    False

def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Odd n → Squarefree n →
    (∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1) →
    ∀ k : ℕ, 3 ≤ k → (∑ r ∈ n.primeFactors, n / r) = n * k + 1 →
    let L := n.primeFactors.lcm (fun r => r - 1)
    L ∣ n - 1 → n.Coprime L → 0 < L → 2 ∣ L →
    n.primeFactors.card % 2 = (k + 1) % 2 → n.primeFactors.card ≤ (L / 2).divisors.card →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1)) →
    3 ∣ n → ¬ 4 ∣ L → ¬ 3 ∣ L → Even k → 4 ≤ k → Odd n.primeFactors.card → Odd (L / 2) →
    (∀ r ∈ n.primeFactors, r = 3 ∨ r % 12 = 11) →
    n % 4 = 3 → n.primeFactors.card % 4 = (k + 1) % 4 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    3417 ≤ n.primeFactors.card →
    (∃ p q m D A Lm : ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      Lm = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * Lm) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * Lm ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ Lm.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * Lm + 1) ∧
      5 ∣ Lm ∧ n % 10 = 1 ∧ ¬ (5 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 10 = 1) ∧
      2 * m * Lm ≤ p * q ∧ A * Lm < q ∧ 2 * m * Lm < q ^ 2) →
    False

def H4 : Prop :=
  ∀ n : ℕ, n.Composite → Odd n → Squarefree n →
    (∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1) →
    ∀ k : ℕ, 3 ≤ k → (∑ r ∈ n.primeFactors, n / r) = n * k + 1 →
    let L := n.primeFactors.lcm (fun r => r - 1)
    L ∣ n - 1 → n.Coprime L → 0 < L → 2 ∣ L →
    n.primeFactors.card % 2 = (k + 1) % 2 → n.primeFactors.card ≤ (L / 2).divisors.card →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1)) →
    3 ∣ n → ¬ 4 ∣ L → ¬ 3 ∣ L → Even k → 4 ≤ k → Odd n.primeFactors.card → Odd (L / 2) →
    (∀ r ∈ n.primeFactors, r = 3 ∨ r % 12 = 11) →
    n % 4 = 3 → n.primeFactors.card % 4 = (k + 1) % 4 → ¬ 5 ∣ n → ¬ 7 ∣ n →
    3417 ≤ n.primeFactors.card →
    (∃ p q m D A Lm : ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      Lm = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * Lm) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * Lm ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ Lm.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * Lm + 1) ∧
      ¬ (5 ∣ Lm) ∧ (∀ r ∈ m.primeFactors, r % 5 ≠ 1) ∧
      2 * m * Lm ≤ p * q ∧ A * Lm < q ∧ 2 * m * Lm < q ^ 2) →
    False

lemma cofactor_pf_eq {n p q : ℕ} (hsqf : Squarefree n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p < q) :
    (n / (p * q)).primeFactors = (n.primeFactors.erase q).erase p ∧ p * q ∣ n := by
  have hn0 : n ≠ 0 := hsqf.ne_zero
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hq_pr := Nat.prime_of_mem_primeFactors hq
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hq_dvd := Nat.dvd_of_mem_primeFactors hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hpq.ne
  have hpq_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hm0 : n / (p * q) ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpq_dvd) (Nat.mul_pos hp_pr.pos hq_pr.pos))
  refine ⟨?_, hpq_dvd⟩
  ext r
  simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨hr_pr, hr_dvd, _⟩
    have hrn : r ∣ n := dvd_trans hr_dvd (Nat.div_dvd_of_dvd hpq_dvd)
    have hr_nep : r ≠ p := by
      intro h; subst h
      have hpp : r * r ∣ n := by
        obtain ⟨k, hk⟩ := hr_dvd
        refine ⟨q * k, ?_⟩
        have hmul : (n / (r * q)) * (r * q) = n := Nat.div_mul_cancel hpq_dvd
        rw [hk] at hmul; linarith
      exact hr_pr.ne_one (Nat.isUnit_iff.mp (hsqf r hpp))
    have hr_neq : r ≠ q := by
      intro h; subst h
      have hqq : r * r ∣ n := by
        obtain ⟨k, hk⟩ := hr_dvd
        refine ⟨p * k, ?_⟩
        have hmul : (n / (p * r)) * (p * r) = n := Nat.div_mul_cancel hpq_dvd
        rw [hk] at hmul; linarith
      exact hr_pr.ne_one (Nat.isUnit_iff.mp (hsqf r hqq))
    exact ⟨hr_nep, hr_neq, hr_pr, hrn, hn0⟩
  · rintro ⟨hr_nep, hr_neq, hr_pr, hrn, _⟩
    have hcop_r : Nat.Coprime r (p * q) :=
      Nat.Coprime.mul_right ((Nat.coprime_primes hr_pr hp_pr).mpr hr_nep) ((Nat.coprime_primes hr_pr hq_pr).mpr hr_neq)
    have hr_dvd : r ∣ n / (p * q) := by
      have hmul : n / (p * q) * (p * q) = n := Nat.div_mul_cancel hpq_dvd
      exact hcop_r.dvd_of_dvd_mul_right (hmul.symm ▸ hrn)
    exact ⟨hr_pr, hr_dvd, hm0⟩

lemma prime_dvd_finset_lcm {s : Finset ℕ} {f : ℕ → ℕ} {p : ℕ} (hp : p.Prime)
    (h : p ∣ s.lcm f) : ∃ r ∈ s, p ∣ f r := by
  induction s using Finset.induction with
  | empty => simp at h; exact absurd h hp.ne_one
  | @insert a t ha ih =>
    rw [Finset.lcm_insert] at h
    change p ∣ (f a).lcm (t.lcm f) at h
    have hmul : p ∣ f a * t.lcm f := dvd_trans h (Nat.lcm_dvd_mul (f a) (t.lcm f))
    rcases hp.dvd_mul.mp hmul with hfa | ht
    · exact ⟨a, Finset.mem_insert_self a t, hfa⟩
    · obtain ⟨r, hrt, hfr⟩ := ih ht
      exact ⟨r, Finset.mem_insert_of_mem hrt, hfr⟩

lemma card_m_le_L_divisors {m L : ℕ} (hm_odd : Odd m) (hL0 : L ≠ 0)
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) :
    m.primeFactors.card ≤ L.divisors.card ∧ ∀ r ∈ m.primeFactors, r ≤ 2 * L + 1 := by
  have hmem : ∀ r ∈ m.primeFactors, (r - 1) / 2 ∈ L.divisors := by
    intro r hr
    rw [Nat.mem_divisors]
    exact ⟨hL ▸ Finset.dvd_lcm hr, hL0⟩
  have hinj : Set.InjOn (fun r => (r - 1) / 2) (m.primeFactors : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    have h1 : Odd r₁ := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr₁)
    have h2 : Odd r₂ := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr₂)
    rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
  refine ⟨Finset.card_le_card_of_injOn (fun r => (r - 1) / 2) hmem hinj, ?_⟩
  intro r hr
  have hdvd : (r - 1) / 2 ∣ L := hL ▸ Finset.dvd_lcm hr
  have hle : (r - 1) / 2 ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) hdvd
  have hodd : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
  rcases hodd with ⟨a, ha⟩; omega

lemma crt_unique_pair {A m L p q p' q' : ℕ}
    (hcop_Am : Nat.Coprime A m) (hcop_m2L : Nat.Coprime m (2 * L))
    (hpq : p < q) (hpq' : p' < q')
    (hbal : A * (p * q) + 1 = m * (p + q))
    (hbal' : A * (p' * q') + 1 = m * (p' + q'))
    (hL : 2 * L ∣ m * (p * q) - 1) (hL' : 2 * L ∣ m * (p' * q') - 1)
    (hlt : p * q < 2 * m * L) (hlt' : p' * q' < 2 * m * L)
    (hm1 : 1 ≤ m * (p * q)) (hm1' : 1 ≤ m * (p' * q')) :
    p' = p ∧ q' = q := by
  have hm_dvd : (m : ℤ) ∣ (p' * q' : ℤ) - (p * q : ℤ) := by
    have h1 : (m : ℤ) ∣ (A : ℤ) * ((p' * q' : ℤ) - (p * q : ℤ)) := by
      refine ⟨((p' + q' : ℕ) : ℤ) - ((p + q : ℕ) : ℤ), ?_⟩
      have hb1 : (A : ℤ) * (p * q : ℤ) + 1 = (m : ℤ) * ((p + q : ℕ) : ℤ) := by exact_mod_cast hbal
      have hb2 : (A : ℤ) * (p' * q' : ℤ) + 1 = (m : ℤ) * ((p' + q' : ℕ) : ℤ) := by exact_mod_cast hbal'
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

lemma hyperbolic_split {n k : ℕ} (ho : Odd n) (hsqf : Squarefree n)
    (hK : ∀ r ∈ n.primeFactors, (r - 1) ∣ n - 1)
    (hsum : (∑ r ∈ n.primeFactors, n / r) = n * k + 1)
    (hnorm : ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ s - 1))
    (hcard4 : 4 ≤ n.primeFactors.card) :
    ∃ p q m D A Lm : ℕ,
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      Lm = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * Lm) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * Lm ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ Lm.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * Lm + 1) ∧
      ((5 ∣ Lm ∧ n % 10 = 1 ∧ ¬ (5 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 10 = 1)) ∨
       (¬ (5 ∣ Lm) ∧ (∀ r ∈ m.primeFactors, r % 5 ≠ 1))) ∧
      ((p * q < 2 * m * Lm ∧
        (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
          2 * Lm ∣ m * (p' * q') - 1 → p' * q' < 2 * m * Lm → p' = p ∧ q' = q)) ∨
       (2 * m * Lm ≤ p * q ∧ A * Lm < q ∧ 2 * m * Lm < q ^ 2)) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero hsqf.ne_zero
  have hS_nat : ∑ r ∈ n.primeFactors, n / r = k * n + 1 := by rw [hsum, mul_comm]
  have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let q := n.primeFactors.max' hne
  have hq : q ∈ n.primeFactors := Finset.max'_mem _ _
  have hqmax : ∀ r ∈ n.primeFactors, r ≤ q := fun r hr => Finset.le_max' _ _ hr
  have hne' : (n.primeFactors.erase q).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hq]; omega)
  let p := (n.primeFactors.erase q).max' hne'
  have hp_er : p ∈ n.primeFactors.erase q := Finset.max'_mem _ _
  have hp : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp_er
  have hp_ne_q : p ≠ q := (Finset.mem_erase.mp hp_er).1
  have hpq : p < q := lt_of_le_of_ne (hqmax p hp) hp_ne_q
  have hpmax : ∀ r ∈ n.primeFactors, r ≠ q → r ≤ p := fun r hr hrne =>
    Finset.le_max' _ _ (Finset.mem_erase.mpr ⟨hrne, hr⟩)
  have hmax : ∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p) :=
    fun r hr => ⟨hqmax r hr, hpmax r hr⟩
  have hp_pr := Nat.prime_of_mem_primeFactors hp
  have hq_pr := Nat.prime_of_mem_primeFactors hq
  have hp_odd : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hq_odd : Odd q := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp_pr.two_le; omega
  have hq5 : 5 ≤ q := by rcases hq_odd with ⟨t, ht⟩; omega
  let m := n / (p * q)
  let D := ∑ r ∈ m.primeFactors, m / r
  let A := m - D % m
  let Lm := m.primeFactors.lcm (fun r => (r - 1) / 2)
  have hpf_pair := cofactor_pf_eq hsqf hp hq hpq
  have hm_pf_eq : m.primeFactors = (n.primeFactors.erase q).erase p := hpf_pair.1
  have hpq_dvd : p * q ∣ n := hpf_pair.2
  have hm_mul : m * (p * q) = n := Nat.div_mul_cancel hpq_dvd
  have hm_sub : m.primeFactors ⊆ n.primeFactors := fun r hr => by
    rw [hm_pf_eq] at hr; exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hm_card : m.primeFactors.card = n.primeFactors.card - 2 := by
    rw [hm_pf_eq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.ne, hp⟩),
      Finset.card_erase_of_mem hq]
    omega
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hsqf.ne_zero (by rw [← hm_mul, h0, zero_mul])
  have hm_gt1 : 1 < m := by
    by_contra hle1
    have hm1 : m = 1 := by omega
    have hcard0 : m.primeFactors.card = 0 := by rw [hm1]; simp
    omega
  have hm_odd : Odd m := (Nat.odd_mul.mp (hm_mul.symm ▸ ho)).1
  have hm3 : 3 ≤ m := by rcases hm_odd with ⟨t, ht⟩; omega
  have hD_eq : D * (p * q) + m * (p + q) = k * m * (p * q) + 1 := by
    have hsplit1 : ∑ r ∈ n.primeFactors, n / r =
        n / q + ∑ r ∈ n.primeFactors.erase q, n / r := (Finset.add_sum_erase _ _ hq).symm
    have hsplit2 : ∑ r ∈ n.primeFactors.erase q, n / r =
        n / p + ∑ r ∈ (n.primeFactors.erase q).erase p, n / r :=
      (Finset.add_sum_erase _ _ hp_er).symm
    have hnq : n / q = m * p := by
      rw [← hm_mul, ← mul_assoc, Nat.mul_div_cancel _ hq_pr.pos]
    have hnp' : n / p = m * q := by
      rw [← hm_mul, mul_comm p q, ← mul_assoc, Nat.mul_div_cancel _ hp_pr.pos]
    have hrem : ∑ r ∈ (n.primeFactors.erase q).erase p, n / r = D * (p * q) := by
      rw [← hm_pf_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_dvd : r ∣ m := Nat.dvd_of_mem_primeFactors hr
      rw [← hm_mul, Nat.mul_div_right_comm hr_dvd]
    rw [hsplit1, hsplit2, hnq, hnp', hrem] at hS_nat
    rw [← hm_mul] at hS_nat
    linarith
  have hcop_Dm : Nat.Coprime D m := by
    refine Nat.coprime_of_dvd fun r hr hrD hrm => ?_
    have hr1 : r ∣ 1 := by
      have h1 : r ∣ D * (p * q) + m * (p + q) :=
        dvd_add (dvd_mul_of_dvd_left hrD _) (dvd_mul_of_dvd_left hrm _)
      have h2 : r ∣ k * m * (p * q) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrm k) _
      rw [hD_eq] at h1
      exact (Nat.dvd_add_right h2).mp h1
    exact hr.not_dvd_one hr1
  have hDmod_pos : 0 < D % m := by
    by_contra h0
    have hmD : m ∣ D := Nat.dvd_of_mod_eq_zero (by omega)
    have h1 : m ∣ 1 := by
      rw [← hcop_Dm.symm.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hmD
    have hle1 : m ≤ 1 := Nat.le_of_dvd Nat.one_pos h1
    omega
  have hDmod_lt : D % m < m := Nat.mod_lt D hm_pos
  have hA_pos : 0 < A := by dsimp [A]; omega
  have hA_lt : A < m := by dsimp [A]; omega
  have hDA_mul : D + A = (D / m + 1) * m := by
    have hdiv_mod := Nat.div_add_mod D m
    dsimp [A]
    have h1 : D + (m - D % m) = m * (D / m) + m := by omega
    rw [h1, add_mul, one_mul, mul_comm]
  have hcop_Am : Nat.Coprime A m := by
    refine Nat.coprime_of_dvd fun r hr hrA hrm => ?_
    have hrD : r ∣ D := by
      have h1 : r ∣ D + A := hDA_mul ▸ dvd_mul_of_dvd_right hrm _
      exact (Nat.dvd_add_left hrA).mp h1
    exact hr.not_dvd_one (hcop_Dm.gcd_eq_one ▸ Nat.dvd_gcd hrD hrm)
  have ht_eq_k : D / m + 1 = k := by
    set t := D / m + 1
    have hZ : (t : ℤ) * (m : ℤ) * ((p * q : ℕ) : ℤ) + (m : ℤ) * ((p + q : ℕ) : ℤ) =
        (k : ℤ) * (m : ℤ) * ((p * q : ℕ) : ℤ) + (A : ℤ) * ((p * q : ℕ) : ℤ) + 1 := by
      have h1 : ((D + A : ℕ) : ℤ) = (t : ℤ) * (m : ℤ) := by exact_mod_cast hDA_mul
      have h2 : (D : ℤ) * ((p * q : ℕ) : ℤ) + (m : ℤ) * ((p + q : ℕ) : ℤ) =
          (k : ℤ) * (m : ℤ) * ((p * q : ℕ) : ℤ) + 1 := by exact_mod_cast hD_eq
      push_cast at h1; nlinarith only [h1, h2]
    have hpq_gt : p + q < p * q := by nlinarith only [hp3, hq5]
    have hmpq1 : (m : ℤ) * ((p + q : ℕ) : ℤ) < (m : ℤ) * ((p * q : ℕ) : ℤ) := by
      have : ((p + q : ℕ) : ℤ) < ((p * q : ℕ) : ℤ) := by exact_mod_cast hpq_gt
      have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
      nlinarith only [this, hmZ]
    have hApq1 : (A : ℤ) * ((p * q : ℕ) : ℤ) + 1 < (m : ℤ) * ((p * q : ℕ) : ℤ) := by
      have hAm1 : (A : ℤ) ≤ (m : ℤ) - 1 := by
        have : (A : ℤ) < (m : ℤ) := by exact_mod_cast hA_lt
        linarith
      have hpq2 : (2 : ℤ) ≤ ((p * q : ℕ) : ℤ) := by exact_mod_cast (show 2 ≤ p * q by nlinarith only [hp3, hq5])
      nlinarith only [hAm1, hpq2]
    have hmpq_pos : (0 : ℤ) < (m : ℤ) * ((p * q : ℕ) : ℤ) := by positivity
    have hApq_pos : (0 : ℤ) < (A : ℤ) * ((p * q : ℕ) : ℤ) := by positivity
    have hmpq2_pos : (0 : ℤ) < (m : ℤ) * ((p + q : ℕ) : ℤ) := by positivity
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (t : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hlt
      nlinarith only [hZ, hle, hmpq1, hmpq_pos, hApq_pos]
    · have hge : (k : ℤ) + 1 ≤ (t : ℤ) := by exact_mod_cast hgt
      nlinarith only [hZ, hge, hApq1, hmpq_pos, hmpq2_pos]
  have hDA : D + A = k * m := ht_eq_k ▸ hDA_mul
  have hbal : A * (p * q) + 1 = m * (p + q) := by
    have h1 : (D + A) * (p * q) = k * m * (p * q) := by rw [hDA]
    linarith
  have hmAp : m < A * p := by
    by_contra hle; push Not at hle
    have h1 : A * p * q ≤ m * q := Nat.mul_le_mul_right q hle
    have h2 : 2 ≤ m * p := by nlinarith only [hm3, hp3]
    nlinarith only [hbal, h1, h2]
  have hAp2m : A * p < 2 * m := by
    have h1 : A * p * q < 2 * m * q := by nlinarith only [hbal, hpq, hm_pos]
    exact (Nat.mul_lt_mul_right hq_pr.pos).mp h1
  have hprod_eq : (A * p - m) * (A * q - m) = m ^ 2 - A := by
    have hmAq : m ≤ A * q := by nlinarith only [hmAp, hpq, hA_pos]
    have hAm2 : A ≤ m ^ 2 := by nlinarith only [hA_lt, hm3]
    zify [hmAp.le, hmAq, hAm2]
    have hbZ : (A : ℤ) * ((p : ℤ) * (q : ℤ)) + 1 = (m : ℤ) * ((p : ℤ) + (q : ℤ)) := by exact_mod_cast hbal
    nlinarith only [hbZ]
  have h2mAq : 2 * m < A * q := by
    by_contra hle; push Not at hle
    have hne_2m : A * q ≠ 2 * m := by
      intro heq
      have hmdvd : m ∣ A * q := ⟨2, by linarith⟩
      have hmq : m ∣ q := hcop_Am.symm.dvd_of_dvd_mul_left hmdvd
      have hq_not_m : q ∉ m.primeFactors := by rw [hm_pf_eq]; simp
      have hcop_qm : Nat.Coprime q m := hq_pr.coprime_iff_not_dvd.mpr fun hqm =>
        hq_not_m (Nat.mem_primeFactors.mpr ⟨hq_pr, hqm, hm_pos.ne'⟩)
      have hle1 : m ≤ 1 := Nat.le_of_dvd Nat.one_pos (hcop_qm.symm.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hmq)
      omega
    have hAqm_le : A * q - m ≤ m - 1 := by omega
    have hApm_le : A * p - m ≤ m - 1 := by omega
    have hmul_le : (A * p - m) * (A * q - m) ≤ (m - 1) * (m - 1) :=
      Nat.mul_le_mul hApm_le hAqm_le
    rw [hprod_eq] at hmul_le
    have hAm2 : A ≤ m ^ 2 := by nlinarith only [hA_lt, hm3]
    zify [hAm2, hm_pos] at hmul_le
    have hAZ : (A : ℤ) < (m : ℤ) := by exact_mod_cast hA_lt
    have hm3Z : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm3
    nlinarith only [hmul_le, hAZ, hm3Z]
  have hq1_dvd : q - 1 ∣ A * p - m := by
    have hq_korselt : q - 1 ∣ n - 1 := hK q hq
    have hmp1 : 1 ≤ m * p := Nat.mul_pos hm_pos hp_pr.pos
    have hident : n - 1 = m * p * (q - 1) + (m * p - 1) := by
      zify [hq_pr.one_le, hmp1, hn0]
      have hmulZ : (m : ℤ) * ((p : ℤ) * (q : ℤ)) = (n : ℤ) := by exact_mod_cast hm_mul
      nlinarith only [hmulZ]
    have hq_div : q - 1 ∣ m * p - 1 := by
      rw [hident] at hq_korselt
      exact (Nat.dvd_add_right (dvd_mul_left (q - 1) (m * p))).mp hq_korselt
    have heq_mp : (A * p - m) * q = m * p - 1 := by
      zify [hmAp.le, hmp1]
      have hbZ : (A : ℤ) * ((p : ℤ) * (q : ℤ)) + 1 = (m : ℤ) * ((p : ℤ) + (q : ℤ)) := by exact_mod_cast hbal
      nlinarith only [hbZ]
    rw [← heq_mp] at hq_div
    have hcop_q : Nat.Coprime (q - 1) q := by
      have h1 : q - 1 + 1 = q := Nat.sub_add_cancel hq_pr.one_le
      rw [← h1]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop_q.dvd_of_dvd_mul_right hq_div
  have hp1_dvd : p - 1 ∣ A * q - m := by
    have hp_korselt : p - 1 ∣ n - 1 := hK p hp
    have hmq1 : 1 ≤ m * q := Nat.mul_pos hm_pos hq_pr.pos
    have hident : n - 1 = m * q * (p - 1) + (m * q - 1) := by
      zify [hp_pr.one_le, hmq1, hn0]
      have hmulZ : (m : ℤ) * ((p : ℤ) * (q : ℤ)) = (n : ℤ) := by exact_mod_cast hm_mul
      nlinarith only [hmulZ]
    have hp_div : p - 1 ∣ m * q - 1 := by
      rw [hident] at hp_korselt
      exact (Nat.dvd_add_right (dvd_mul_left (p - 1) (m * q))).mp hp_korselt
    have heq_mq : (A * q - m) * p = m * q - 1 := by
      have hmAq : m ≤ A * q := by omega
      zify [hmAq, hmq1]
      have hbZ : (A : ℤ) * ((p : ℤ) * (q : ℤ)) + 1 = (m : ℤ) * ((p : ℤ) + (q : ℤ)) := by exact_mod_cast hbal
      nlinarith only [hbZ]
    rw [← heq_mq] at hp_div
    have hcop_p : Nat.Coprime (p - 1) p := by
      have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pr.one_le
      rw [← h1]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact hcop_p.dvd_of_dvd_mul_right hp_div
  have hL0 : Lm ≠ 0 := by
    have hpos : ∀ s : Finset ℕ, (∀ r ∈ s, 0 < (r - 1) / 2) → 0 < s.lcm (fun r => (r - 1) / 2) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hs
        rw [Finset.lcm_insert]
        exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero
          (hs a (Finset.mem_insert_self a t)).ne'
          (ih fun r hr => hs r (Finset.mem_insert_of_mem hr)).ne')
    exact (hpos m.primeFactors fun r hrm => by
      have hrp := Nat.prime_of_mem_primeFactors hrm
      have hro : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
      rcases hro with ⟨t, ht⟩; have := hrp.two_le; omega).ne'
  have hL2 : 2 * Lm ∣ n - 1 := by
    have hhalf : Lm ∣ (n - 1) / 2 := by
      refine Finset.lcm_dvd fun r hrm => ?_
      have hr_korselt : r - 1 ∣ n - 1 := hK r (hm_sub hrm)
      have hrodd : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
      rcases hrodd with ⟨a, ha⟩
      rcases ho with ⟨b, hb⟩
      have h1 : 2 * a ∣ 2 * b := by
        have hr1 : r - 1 = 2 * a := by omega
        have hn1 : n - 1 = 2 * b := by omega
        rwa [hr1, hn1] at hr_korselt
      have h2 : a ∣ b := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h1
      have ha_eq : (r - 1) / 2 = a := by omega
      have hb_eq : (n - 1) / 2 = b := by omega
      rwa [ha_eq, hb_eq]
    rcases ho with ⟨b, hb⟩
    have hb_eq : (n - 1) / 2 = b := by omega
    rw [hb_eq] at hhalf
    have hmul2 : 2 * Lm ∣ 2 * b := Nat.mul_dvd_mul_left 2 hhalf
    have hn1 : n - 1 = 2 * b := by omega
    rwa [hn1]
  have hcop_m2L : Nat.Coprime m (2 * Lm) := by
    refine Nat.coprime_of_dvd fun r hr hrm hr2L => ?_
    have hrm_pf : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm_pos.ne'⟩
    rcases hr.dvd_mul.mp hr2L with hr2 | hrL
    · have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
      rw [hr_eq2] at hrm
      rcases hm_odd with ⟨t, ht⟩
      rcases hrm with ⟨u, hu⟩; omega
    · obtain ⟨s, hsm, hrs⟩ := prime_dvd_finset_lcm hr hrL
      have hs_dvd : r ∣ s - 1 := dvd_trans hrs (Nat.div_dvd_of_dvd (by
        rcases hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hsm) with ⟨t, ht⟩
        exact ⟨t, by omega⟩))
      exact hnorm r (hm_sub hrm_pf) s (hm_sub hsm) hs_dvd
  obtain ⟨hcard_div, hr_le⟩ := card_m_le_L_divisors hm_odd hL0 rfl
  have hPdiv : n.primeFactors.card - 2 ≤ Lm.divisors.card := by rwa [← hm_card]
  have hm1 : 1 ≤ m * (p * q) := by rw [hm_mul]; exact hn0
  have h5split :
      (5 ∣ Lm ∧ n % 10 = 1 ∧ ¬ (5 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 10 = 1)) ∨
      (¬ (5 ∣ Lm) ∧ (∀ r ∈ m.primeFactors, r % 5 ≠ 1)) := by
    by_cases h5L : 5 ∣ Lm
    · left
      have h10 : 10 ∣ n - 1 := by
        rcases h5L with ⟨t, ht⟩
        exact dvd_trans ⟨t, by linarith⟩ hL2
      have hn10 : n % 10 = 1 := by rcases h10 with ⟨u, hu⟩; omega
      have hnot5n : ¬ (5 ∣ n) := fun ⟨u, hu⟩ => by omega
      have hex10 : ∃ r ∈ m.primeFactors, r % 10 = 1 := by
        obtain ⟨r, hrm, hr5⟩ := prime_dvd_finset_lcm Nat.prime_five h5L
        have hro : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
        rcases hro with ⟨a, ha⟩
        rcases hr5 with ⟨b, hb⟩
        exact ⟨r, hrm, by omega⟩
      exact ⟨h5L, hn10, hnot5n, hex10⟩
    · right
      refine ⟨h5L, fun r hrm hmod => ?_⟩
      have hro : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
      have h5d : 5 ∣ (r - 1) / 2 := by rcases hro with ⟨a, ha⟩; exact ⟨a / 5, by omega⟩
      exact h5L (dvd_trans h5d (Finset.dvd_lcm hrm))
  have hpqsplit :
      (p * q < 2 * m * Lm ∧
        (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
          2 * Lm ∣ m * (p' * q') - 1 → p' * q' < 2 * m * Lm → p' = p ∧ q' = q)) ∨
      (2 * m * Lm ≤ p * q ∧ A * Lm < q ∧ 2 * m * Lm < q ^ 2) := by
    by_cases hlt : p * q < 2 * m * Lm
    · left
      refine ⟨hlt, fun p' q' hpq' hbal' hL' hlt' => ?_⟩
      have hm1' : 1 ≤ m * (p' * q') := by
        by_contra! h0
        have hpq0 : p' * q' = 0 := by
          rcases Nat.eq_zero_or_pos (p' * q') with h | h
          · exact h
          · exfalso; have := Nat.mul_pos hm_pos h; omega
        rw [hpq0, mul_zero, zero_add] at hbal'
        have hle1 : m ≤ 1 := Nat.le_of_dvd Nat.one_pos ⟨p' + q', hbal'⟩
        omega
      exact crt_unique_pair hcop_Am hcop_m2L hpq hpq' hbal hbal' (by rwa [hm_mul]) hL' hlt hlt' hm1 hm1'
    · right
      have hge : 2 * m * Lm ≤ p * q := Nat.le_of_not_lt hlt
      have hALq : A * Lm < q := by
        have h1 : A * p * Lm < 2 * m * Lm := Nat.mul_lt_mul_of_pos_right hAp2m (Nat.pos_of_ne_zero hL0)
        have h2 : p * (A * Lm) < p * q := by nlinarith only [h1, hge]
        exact (Nat.mul_lt_mul_left hp_pr.pos).mp h2
      have h2mLq2 : 2 * m * Lm < q ^ 2 := by
        have h1 : p * q < q * q := Nat.mul_lt_mul_of_pos_right hpq hq_pr.pos
        nlinarith only [hge, h1]
      exact ⟨hge, hALq, h2mLq2⟩
  exact ⟨p, q, m, D, A, Lm, hp, hq, hpq, hmax, rfl, rfl, rfl, rfl, hbal, hDA, hcop_Am, hcop_m2L,
    hmAp, hAp2m, h2mAq, hprod_eq, hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le, h5split, hpqsplit⟩


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H2_R1.H2]
  intro n hc ho hf hK k hk3 hsum hLdvd hnL hL0 h2L hpar hLdiv hnorm h3n h4L hnot3L hevk hk4 hodd hoddL hmod12 hn4 hc4 h5n h7n hcard
  obtain ⟨p, q, m, D, A, Lm, hp, hq, hpq, hmax, hm, hD, hA, hLm, hbal, hDA, hcop_Am, hcop_m2L,
    hmAp, hAp2m, h2mAq, hprod_eq, hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le, h5split, hpqsplit⟩ :=
    hyperbolic_split ho hf hK hsum hnorm (by omega)
  rcases hpqsplit with ⟨hlt, hcrt⟩ | ⟨hge, hALq, h2mLq2⟩
  · rcases h5split with ⟨h5L, hn10, hnot5n, hex10⟩ | ⟨hnot5L, hno5⟩
    · exact h1 n hc ho hf hK k hk3 hsum hLdvd hnL hL0 h2L hpar hLdiv hnorm h3n h4L hnot3L hevk hk4 hodd hoddL hmod12 hn4 hc4 h5n h7n hcard
        ⟨p, q, m, D, A, Lm, hp, hq, hpq, hmax, hm, hD, hA, hLm, hbal, hDA, hcop_Am, hcop_m2L,
          hmAp, hAp2m, h2mAq, hprod_eq, hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le,
          h5L, hn10, hnot5n, hex10, hlt, hcrt⟩
    · exact h2 n hc ho hf hK k hk3 hsum hLdvd hnL hL0 h2L hpar hLdiv hnorm h3n h4L hnot3L hevk hk4 hodd hoddL hmod12 hn4 hc4 h5n h7n hcard
        ⟨p, q, m, D, A, Lm, hp, hq, hpq, hmax, hm, hD, hA, hLm, hbal, hDA, hcop_Am, hcop_m2L,
          hmAp, hAp2m, h2mAq, hprod_eq, hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le,
          hnot5L, hno5, hlt, hcrt⟩
  · rcases h5split with ⟨h5L, hn10, hnot5n, hex10⟩ | ⟨hnot5L, hno5⟩
    · exact h3 n hc ho hf hK k hk3 hsum hLdvd hnL hL0 h2L hpar hLdiv hnorm h3n h4L hnot3L hevk hk4 hodd hoddL hmod12 hn4 hc4 h5n h7n hcard
        ⟨p, q, m, D, A, Lm, hp, hq, hpq, hmax, hm, hD, hA, hLm, hbal, hDA, hcop_Am, hcop_m2L,
          hmAp, hAp2m, h2mAq, hprod_eq, hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le,
          h5L, hn10, hnot5n, hex10, hge, hALq, h2mLq2⟩
    · exact h4 n hc ho hf hK k hk3 hsum hLdvd hnL hL0 h2L hpar hLdiv hnorm h3n h4L hnot3L hevk hk4 hodd hoddL hmod12 hn4 hc4 h5n h7n hcard
        ⟨p, q, m, D, A, Lm, hp, hq, hpq, hmax, hm, hD, hA, hLm, hbal, hDA, hcop_Am, hcop_m2L,
          hmAp, hAp2m, h2mAq, hprod_eq, hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le,
          hnot5L, hno5, hge, hALq, h2mLq2⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H2_R1_H2_R1_H2_R1
