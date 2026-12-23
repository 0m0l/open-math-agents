import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1_H2_R1

/-!
# Cyclic cofactor totient and 5-adic / 7-adic LCM reduction of R1.H3.R1.H1.R1.H2.R1.H4

Reduction `AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R1.H1.R1.H2.R1.H4.R1`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1_H2_R1_H4_R1

open scoped BigOperators Nat

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Squarefree m →
    let D := ∑ r ∈ m.primeFactors, m / r
    D < m →
    let g := m - D
    13 ≤ g → g.Coprime m →
    let K := m.primeFactors.lcm (fun r => r - 1)
    m.Coprime K → g * K < 2 * m →
    ∀ x p q : ℕ,
      0 < x → g * x < 2 * m ^ 2 →
      Nat.ModEq m (g * x) (m - 1) → Nat.ModEq K (m * x) 1 →
      p * q = x → p + q = (g * x + 1) / m →
      p.Prime → q.Prime → p < q → q < m →
      (∀ r ∈ m.primeFactors, r < p) →
      (q - 1) ∣ g * p - m → (p - 1) ∣ g * q - m →
      (m * x) % 12 = 1 → (g + (p - 1) * (q - 1)) % 24 = 1 → 4 * (m * x) ^ 2 < g ^ 15 →
      (∃ y : ZMod K, y ^ 2 = ((g : ZMod K) + m) ^ 2 - 4 * (m : ZMod K) ^ 3) →
      g * x + 1 = m * (p + q) → K ∣ m * x - 1 →
      m < g * p → g * p < 2 * m → (g * p - m) * (g * q - m) = m ^ 2 - g →
      2 * m < g ^ 3 → p < g ^ 2 → q ^ 2 < g * p ^ 2 →
      K < g ^ 2 → m.primeFactors.card ≤ (K / 2).divisors.card →
      (∀ r ∈ m.primeFactors, r ≤ K + 1) →
      Even m.primeFactors.card → (g % 12 = 1 ∨ g % 12 = 9) →
      (∀ r ∈ m.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5)) →
      (∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1)) →
      ¬ 4 ∣ K → ¬ 3 ∣ K → (∀ r ∈ m.primeFactors, r % 12 = 11) → m % 12 = 1 →
      ¬ 5 ∣ m → ¬ 7 ∣ m → (m.primeFactors.card % 6 = 0 ∨ m.primeFactors.card % 6 = 2) →
      ((p % 4 = 1 ∧ q % 4 = 1 ∧ g % 8 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3 ∧ g % 8 = 5)) →
      1434 ≤ m.primeFactors.card → 2000 < p →
        Nat.Coprime m m.totient → 2 ^ m.primeFactors.card ∣ m.totient →
        5 ∣ K → (m * x) % 60 = 1 → ¬ (5 ∣ m) → (∃ r ∈ m.primeFactors, r % 10 = 1) →
        7 ∣ K → (m * x) % 84 = 1 → ¬ (7 ∣ m) → (∃ r ∈ m.primeFactors, r % 14 = 1) →
        False

def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Squarefree m →
    let D := ∑ r ∈ m.primeFactors, m / r
    D < m →
    let g := m - D
    13 ≤ g → g.Coprime m →
    let K := m.primeFactors.lcm (fun r => r - 1)
    m.Coprime K → g * K < 2 * m →
    ∀ x p q : ℕ,
      0 < x → g * x < 2 * m ^ 2 →
      Nat.ModEq m (g * x) (m - 1) → Nat.ModEq K (m * x) 1 →
      p * q = x → p + q = (g * x + 1) / m →
      p.Prime → q.Prime → p < q → q < m →
      (∀ r ∈ m.primeFactors, r < p) →
      (q - 1) ∣ g * p - m → (p - 1) ∣ g * q - m →
      (m * x) % 12 = 1 → (g + (p - 1) * (q - 1)) % 24 = 1 → 4 * (m * x) ^ 2 < g ^ 15 →
      (∃ y : ZMod K, y ^ 2 = ((g : ZMod K) + m) ^ 2 - 4 * (m : ZMod K) ^ 3) →
      g * x + 1 = m * (p + q) → K ∣ m * x - 1 →
      m < g * p → g * p < 2 * m → (g * p - m) * (g * q - m) = m ^ 2 - g →
      2 * m < g ^ 3 → p < g ^ 2 → q ^ 2 < g * p ^ 2 →
      K < g ^ 2 → m.primeFactors.card ≤ (K / 2).divisors.card →
      (∀ r ∈ m.primeFactors, r ≤ K + 1) →
      Even m.primeFactors.card → (g % 12 = 1 ∨ g % 12 = 9) →
      (∀ r ∈ m.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5)) →
      (∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1)) →
      ¬ 4 ∣ K → ¬ 3 ∣ K → (∀ r ∈ m.primeFactors, r % 12 = 11) → m % 12 = 1 →
      ¬ 5 ∣ m → ¬ 7 ∣ m → (m.primeFactors.card % 6 = 0 ∨ m.primeFactors.card % 6 = 2) →
      ((p % 4 = 1 ∧ q % 4 = 1 ∧ g % 8 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3 ∧ g % 8 = 5)) →
      1434 ≤ m.primeFactors.card → 2000 < p →
        Nat.Coprime m m.totient → 2 ^ m.primeFactors.card ∣ m.totient →
        5 ∣ K → (m * x) % 60 = 1 → ¬ (5 ∣ m) → (∃ r ∈ m.primeFactors, r % 10 = 1) →
        ¬ (7 ∣ K) → (∀ r ∈ m.primeFactors, r % 7 ≠ 1) →
        False

def H3 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Squarefree m →
    let D := ∑ r ∈ m.primeFactors, m / r
    D < m →
    let g := m - D
    13 ≤ g → g.Coprime m →
    let K := m.primeFactors.lcm (fun r => r - 1)
    m.Coprime K → g * K < 2 * m →
    ∀ x p q : ℕ,
      0 < x → g * x < 2 * m ^ 2 →
      Nat.ModEq m (g * x) (m - 1) → Nat.ModEq K (m * x) 1 →
      p * q = x → p + q = (g * x + 1) / m →
      p.Prime → q.Prime → p < q → q < m →
      (∀ r ∈ m.primeFactors, r < p) →
      (q - 1) ∣ g * p - m → (p - 1) ∣ g * q - m →
      (m * x) % 12 = 1 → (g + (p - 1) * (q - 1)) % 24 = 1 → 4 * (m * x) ^ 2 < g ^ 15 →
      (∃ y : ZMod K, y ^ 2 = ((g : ZMod K) + m) ^ 2 - 4 * (m : ZMod K) ^ 3) →
      g * x + 1 = m * (p + q) → K ∣ m * x - 1 →
      m < g * p → g * p < 2 * m → (g * p - m) * (g * q - m) = m ^ 2 - g →
      2 * m < g ^ 3 → p < g ^ 2 → q ^ 2 < g * p ^ 2 →
      K < g ^ 2 → m.primeFactors.card ≤ (K / 2).divisors.card →
      (∀ r ∈ m.primeFactors, r ≤ K + 1) →
      Even m.primeFactors.card → (g % 12 = 1 ∨ g % 12 = 9) →
      (∀ r ∈ m.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5)) →
      (∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1)) →
      ¬ 4 ∣ K → ¬ 3 ∣ K → (∀ r ∈ m.primeFactors, r % 12 = 11) → m % 12 = 1 →
      ¬ 5 ∣ m → ¬ 7 ∣ m → (m.primeFactors.card % 6 = 0 ∨ m.primeFactors.card % 6 = 2) →
      ((p % 4 = 1 ∧ q % 4 = 1 ∧ g % 8 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3 ∧ g % 8 = 5)) →
      1434 ≤ m.primeFactors.card → 2000 < p →
        Nat.Coprime m m.totient → 2 ^ m.primeFactors.card ∣ m.totient →
        ¬ (5 ∣ K) → (∀ r ∈ m.primeFactors, r % 5 ≠ 1) →
        7 ∣ K → (m * x) % 84 = 1 → ¬ (7 ∣ m) → (∃ r ∈ m.primeFactors, r % 14 = 1) →
        False

def H4 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Squarefree m →
    let D := ∑ r ∈ m.primeFactors, m / r
    D < m →
    let g := m - D
    13 ≤ g → g.Coprime m →
    let K := m.primeFactors.lcm (fun r => r - 1)
    m.Coprime K → g * K < 2 * m →
    ∀ x p q : ℕ,
      0 < x → g * x < 2 * m ^ 2 →
      Nat.ModEq m (g * x) (m - 1) → Nat.ModEq K (m * x) 1 →
      p * q = x → p + q = (g * x + 1) / m →
      p.Prime → q.Prime → p < q → q < m →
      (∀ r ∈ m.primeFactors, r < p) →
      (q - 1) ∣ g * p - m → (p - 1) ∣ g * q - m →
      (m * x) % 12 = 1 → (g + (p - 1) * (q - 1)) % 24 = 1 → 4 * (m * x) ^ 2 < g ^ 15 →
      (∃ y : ZMod K, y ^ 2 = ((g : ZMod K) + m) ^ 2 - 4 * (m : ZMod K) ^ 3) →
      g * x + 1 = m * (p + q) → K ∣ m * x - 1 →
      m < g * p → g * p < 2 * m → (g * p - m) * (g * q - m) = m ^ 2 - g →
      2 * m < g ^ 3 → p < g ^ 2 → q ^ 2 < g * p ^ 2 →
      K < g ^ 2 → m.primeFactors.card ≤ (K / 2).divisors.card →
      (∀ r ∈ m.primeFactors, r ≤ K + 1) →
      Even m.primeFactors.card → (g % 12 = 1 ∨ g % 12 = 9) →
      (∀ r ∈ m.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5)) →
      (∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1)) →
      ¬ 4 ∣ K → ¬ 3 ∣ K → (∀ r ∈ m.primeFactors, r % 12 = 11) → m % 12 = 1 →
      ¬ 5 ∣ m → ¬ 7 ∣ m → (m.primeFactors.card % 6 = 0 ∨ m.primeFactors.card % 6 = 2) →
      ((p % 4 = 1 ∧ q % 4 = 1 ∧ g % 8 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3 ∧ g % 8 = 5)) →
      1434 ≤ m.primeFactors.card → 2000 < p →
        Nat.Coprime m m.totient → 2 ^ m.primeFactors.card ∣ m.totient →
        ¬ (5 ∣ K) → (∀ r ∈ m.primeFactors, r % 5 ≠ 1) →
        ¬ (7 ∣ K) → (∀ r ∈ m.primeFactors, r % 7 ≠ 1) →
        False

lemma prod_primeFactors_of_sqf {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have h1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp)
    have hle1 : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ n.factorization p := by omega
      have hsq_dvd : p * p ∣ n := by
        rw [← sq]
        exact (pow_dvd_pow p h2).trans (n.ordProj_dvd p)
      exact (Nat.squarefree_iff_prime_squarefree.mp hsq p hp_prime) hsq_dvd
    omega
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [h1 p hp, pow_one]

lemma totient_eq_prod_of_sqf {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro hs
      have ha_p : a.Prime := hs a (Finset.mem_insert_self a t)
      have hcop : Nat.Coprime a (∏ p ∈ t, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_p (hs p (Finset.mem_insert_of_mem hp))).mpr
          (fun hEq => ha (hEq ▸ hp))
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop,
        Nat.totient_prime ha_p, ih (fun p hp => hs p (Finset.mem_insert_of_mem hp))]
  conv_lhs => rw [← prod_primeFactors_of_sqf hn0 hsq]
  exact haux n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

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

lemma cyclic_mod57_split {m x : ℕ} (hm1 : 1 < m) (hodd : Odd m) (hsqf : Squarefree m)
    (hmK : m.Coprime (m.primeFactors.lcm (fun r => r - 1)))
    (hmx12 : (m * x) % 12 = 1)
    (hKdvd : m.primeFactors.lcm (fun r => r - 1) ∣ m * x - 1)
    (hnorm : ∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1)) :
    let K := m.primeFactors.lcm (fun r => r - 1)
    Nat.Coprime m m.totient ∧ 2 ^ m.primeFactors.card ∣ m.totient ∧
    ((5 ∣ K ∧ (m * x) % 60 = 1 ∧ ¬ (5 ∣ m) ∧ (∃ r ∈ m.primeFactors, r % 10 = 1)) ∨
     (¬ (5 ∣ K) ∧ (∀ r ∈ m.primeFactors, r % 5 ≠ 1))) ∧
    ((7 ∣ K ∧ (m * x) % 84 = 1 ∧ ¬ (7 ∣ m) ∧ (∃ r ∈ m.primeFactors, r % 14 = 1)) ∨
     (¬ (7 ∣ K) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1))) := by
  dsimp only
  set K := m.primeFactors.lcm (fun r => r - 1)
  have hm0 : 0 < m := by omega
  have htot_eq : m.totient = ∏ r ∈ m.primeFactors, (r - 1) :=
    totient_eq_prod_of_sqf hm0.ne' hsqf
  have hcop_tot : Nat.Coprime m m.totient := by
    rw [htot_eq]
    refine Nat.coprime_of_dvd fun r hr hrm hrtot => ?_
    have hrpf : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrm, hm0.ne'⟩
    obtain ⟨s, hsm, hrs⟩ := (hr.prime.dvd_finsetProd_iff _).mp hrtot
    exact hnorm r hrpf s hsm hrs
  have h2pow : 2 ^ m.primeFactors.card ∣ m.totient := by
    rw [htot_eq]
    have haux : ∀ s : Finset ℕ, (∀ r ∈ s, 2 ∣ r - 1) → 2 ^ s.card ∣ ∏ r ∈ s, (r - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hs
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_dvd_mul (hs a (Finset.mem_insert_self a t))
          (ih fun r hr => hs r (Finset.mem_insert_of_mem hr))
    exact haux m.primeFactors fun r hr => by
      rcases hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr) with ⟨t, ht⟩
      exact ⟨t, by omega⟩
  have h5split : (5 ∣ K ∧ (m * x) % 60 = 1 ∧ ¬ (5 ∣ m) ∧ (∃ r ∈ m.primeFactors, r % 10 = 1)) ∨
      (¬ (5 ∣ K) ∧ (∀ r ∈ m.primeFactors, r % 5 ≠ 1)) := by
    by_cases h5K : 5 ∣ K
    · left
      have h5mx : 5 ∣ m * x - 1 := dvd_trans h5K hKdvd
      have hmx60 : (m * x) % 60 = 1 := by rcases h5mx with ⟨t, ht⟩; omega
      have hnot5m : ¬ (5 ∣ m) := fun h5m =>
        Nat.prime_five.not_dvd_one (hmK.gcd_eq_one ▸ Nat.dvd_gcd h5m h5K)
      have hex5 : ∃ r ∈ m.primeFactors, r % 10 = 1 := by
        obtain ⟨r, hrm, hr5⟩ := prime_dvd_finset_lcm Nat.prime_five h5K
        have hro : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
        rcases hro with ⟨a, ha⟩; rcases hr5 with ⟨b, hb⟩; exact ⟨r, hrm, by omega⟩
      exact ⟨h5K, hmx60, hnot5m, hex5⟩
    · right
      refine ⟨h5K, fun r hrm hmod => ?_⟩
      exact h5K (dvd_trans ⟨(r - 1) / 5, by omega⟩ (Finset.dvd_lcm hrm))
  have h7split : (7 ∣ K ∧ (m * x) % 84 = 1 ∧ ¬ (7 ∣ m) ∧ (∃ r ∈ m.primeFactors, r % 14 = 1)) ∨
      (¬ (7 ∣ K) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1)) := by
    by_cases h7K : 7 ∣ K
    · left
      have h7mx : 7 ∣ m * x - 1 := dvd_trans h7K hKdvd
      have hmx84 : (m * x) % 84 = 1 := by rcases h7mx with ⟨t, ht⟩; omega
      have hnot7m : ¬ (7 ∣ m) := fun h7m =>
        (by decide : Nat.Prime 7).not_dvd_one (hmK.gcd_eq_one ▸ Nat.dvd_gcd h7m h7K)
      have hex7 : ∃ r ∈ m.primeFactors, r % 14 = 1 := by
        obtain ⟨r, hrm, hr7⟩ := prime_dvd_finset_lcm (by decide : Nat.Prime 7) h7K
        have hro : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
        rcases hro with ⟨a, ha⟩; rcases hr7 with ⟨b, hb⟩; exact ⟨r, hrm, by omega⟩
      exact ⟨h7K, hmx84, hnot7m, hex7⟩
    · right
      refine ⟨h7K, fun r hrm hmod => ?_⟩
      exact h7K (dvd_trans ⟨(r - 1) / 7, by omega⟩ (Finset.dvd_lcm hrm))
  exact ⟨hcop_tot, h2pow, h5split, h7split⟩


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1_H2_R1.H4]
  intro m hm1 hodd hsqf hDm hg13 hgcop hmK hgK2m x p q hx0 hgx2m hmodm hmodK hpq hsum hppr hqpr hlt hqm hmax hq1 hp1 hmx12 hmod24 hbound hquad hbal hKdvd hmgp hgp2m hprod h2mg3 hpg2 hq2gp2 hKg2 hKdiv hrK hev hg12 hmod6 hnorm h4K h3K hmod12 hm12 h5m h7m hcard6 hpqg hcard hp2000
  obtain ⟨hcop_tot, h2pow, h5split, h7split⟩ :=
    cyclic_mod57_split hm1 hodd hsqf hmK hmx12 hKdvd hnorm
  rcases h5split with ⟨h5K, hmx60, hnot5m, hex5⟩ | ⟨h5K, hno5⟩
  · rcases h7split with ⟨h7K, hmx84, hnot7m, hex7⟩ | ⟨h7K, hno7⟩
    · exact h1 m hm1 hodd hsqf hDm hg13 hgcop hmK hgK2m x p q hx0 hgx2m hmodm hmodK hpq hsum hppr hqpr hlt hqm hmax hq1 hp1 hmx12 hmod24 hbound hquad hbal hKdvd hmgp hgp2m hprod h2mg3 hpg2 hq2gp2 hKg2 hKdiv hrK hev hg12 hmod6 hnorm h4K h3K hmod12 hm12 h5m h7m hcard6 hpqg hcard hp2000 hcop_tot h2pow h5K hmx60 hnot5m hex5 h7K hmx84 hnot7m hex7
    · exact h2 m hm1 hodd hsqf hDm hg13 hgcop hmK hgK2m x p q hx0 hgx2m hmodm hmodK hpq hsum hppr hqpr hlt hqm hmax hq1 hp1 hmx12 hmod24 hbound hquad hbal hKdvd hmgp hgp2m hprod h2mg3 hpg2 hq2gp2 hKg2 hKdiv hrK hev hg12 hmod6 hnorm h4K h3K hmod12 hm12 h5m h7m hcard6 hpqg hcard hp2000 hcop_tot h2pow h5K hmx60 hnot5m hex5 h7K hno7
  · rcases h7split with ⟨h7K, hmx84, hnot7m, hex7⟩ | ⟨h7K, hno7⟩
    · exact h3 m hm1 hodd hsqf hDm hg13 hgcop hmK hgK2m x p q hx0 hgx2m hmodm hmodK hpq hsum hppr hqpr hlt hqm hmax hq1 hp1 hmx12 hmod24 hbound hquad hbal hKdvd hmgp hgp2m hprod h2mg3 hpg2 hq2gp2 hKg2 hKdiv hrK hev hg12 hmod6 hnorm h4K h3K hmod12 hm12 h5m h7m hcard6 hpqg hcard hp2000 hcop_tot h2pow h5K hno5 h7K hmx84 hnot7m hex7
    · exact h4 m hm1 hodd hsqf hDm hg13 hgcop hmK hgK2m x p q hx0 hgx2m hmodm hmodK hpq hsum hppr hqpr hlt hqm hmax hq1 hp1 hmx12 hmod24 hbound hquad hbal hKdvd hmgp hgp2m hprod h2mg3 hpg2 hq2gp2 hKg2 hKdiv hrK hev hg12 hmod6 hnorm h4K h3K hmod12 hm12 h5m h7m hcard6 hpqg hcard hp2000 hcop_tot h2pow h5K hno5 h7K hno7

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1_H2_R1_H4_R1
