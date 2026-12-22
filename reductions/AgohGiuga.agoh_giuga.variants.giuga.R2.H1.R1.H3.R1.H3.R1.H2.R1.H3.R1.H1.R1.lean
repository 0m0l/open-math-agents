import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

/-!
# Upgraded size bounds, cyclic-totient coprimality, and 19-adic / 23-adic split

Reduction `AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1.R1` of `AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H3.R1.H3.R1.H2.R1.H3.R1.H1`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1

open AgohGiuga
open scoped BigOperators Nat

def H1 : Prop :=
 ∀ n : ℕ, let P := n.primeFactors;
 Squarefree n → n % 1980 = 111 → ¬ (11 ∣ n) → P.card % 8 = 1 → 10 ^ 1440000 ≤ P.card →
 (∀ p ∈ P, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
 (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
 (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
 n % 27 = (9 * (P.card + 7) + 3) % 27 →
 ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
 (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
 let m := n / (p * q)
 let D := ∑ r ∈ m.primeFactors, m / r
 let A := m - D % m
 let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
 A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧
 m % 12 = 3 ∧ ¬ (9 ∣ m) ∧
 ((m % 8 = 7 ∧ A % 48 = 17) ∨ (m % 8 = 3 ∧ A % 48 = 41)) ∧
 Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
 p < A ^ 2 ∧ m < A ^ 3 ∧ 16 * q < m ∧ m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
 10 ^ 198000000 < L ∧ 30 * 10 ^ 198000000 < p ∧ 10 ^ 132000000 < A ∧ 10 ^ 330000000 < q ∧ 7 * 10 ^ 396000000 < m ∧ 210 * 10 ^ 924000000 < n ∧
 15 * q ^ 2 < m * p ∧ 15 * n ^ 2 < 8 * A ^ 15 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
 10 ^ (P.card - 1) < n ∧ 10 ^ L.primeFactors.card < L ∧ 2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
 (15333 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
 ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
 30 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ 5 ∣ L ∧ ¬ (7 ∣ L) ∧ 11 ∣ L ∧
 (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1) ∧ (∃ r ∈ m.primeFactors, r % 132 = 23) ∧
 13 ∣ L ∧ 17 ∣ L ∧ ¬ (13 ∣ n) ∧ ¬ (17 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 156 = 131) ∧ (∃ r ∈ m.primeFactors, r % 204 = 35) ∧ 2 * 10 ^ 8 ≤ L.primeFactors.card ∧ P.card - 2 ≤ L.divisors.card ∧
 (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧ 30 * L < p ∧ A * L < q ∧
 2 * m * L ≤ p * q ∧ 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2 ∧ 15 * L ^ 2 < 2 * A ^ 3 ∧
 Nat.Coprime n n.totient ∧ 19 ∣ L ∧ 23 ∣ L ∧ ¬ (19 ∣ n) ∧ ¬ (23 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 228 = 191) ∧ (∃ r ∈ m.primeFactors, r % 276 = 47)) →
  False

def H2 : Prop :=
 ∀ n : ℕ, let P := n.primeFactors;
 Squarefree n → n % 1980 = 111 → ¬ (11 ∣ n) → P.card % 8 = 1 → 10 ^ 1440000 ≤ P.card →
 (∀ p ∈ P, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
 (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
 (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
 n % 27 = (9 * (P.card + 7) + 3) % 27 →
 ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
 (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
 let m := n / (p * q)
 let D := ∑ r ∈ m.primeFactors, m / r
 let A := m - D % m
 let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
 A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧
 m % 12 = 3 ∧ ¬ (9 ∣ m) ∧
 ((m % 8 = 7 ∧ A % 48 = 17) ∨ (m % 8 = 3 ∧ A % 48 = 41)) ∧
 Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
 p < A ^ 2 ∧ m < A ^ 3 ∧ 16 * q < m ∧ m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
 10 ^ 198000000 < L ∧ 30 * 10 ^ 198000000 < p ∧ 10 ^ 132000000 < A ∧ 10 ^ 330000000 < q ∧ 7 * 10 ^ 396000000 < m ∧ 210 * 10 ^ 924000000 < n ∧
 15 * q ^ 2 < m * p ∧ 15 * n ^ 2 < 8 * A ^ 15 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
 10 ^ (P.card - 1) < n ∧ 10 ^ L.primeFactors.card < L ∧ 2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
 (15333 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
 ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
 30 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ 5 ∣ L ∧ ¬ (7 ∣ L) ∧ 11 ∣ L ∧
 (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1) ∧ (∃ r ∈ m.primeFactors, r % 132 = 23) ∧
 13 ∣ L ∧ 17 ∣ L ∧ ¬ (13 ∣ n) ∧ ¬ (17 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 156 = 131) ∧ (∃ r ∈ m.primeFactors, r % 204 = 35) ∧ 2 * 10 ^ 8 ≤ L.primeFactors.card ∧ P.card - 2 ≤ L.divisors.card ∧
 (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧ 30 * L < p ∧ A * L < q ∧
 2 * m * L ≤ p * q ∧ 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2 ∧ 15 * L ^ 2 < 2 * A ^ 3 ∧
 Nat.Coprime n n.totient ∧ 19 ∣ L ∧ ¬ (23 ∣ L) ∧ ¬ (19 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 228 = 191) ∧ (∀ r ∈ m.primeFactors, r % 23 ≠ 1)) →
  False

def H3 : Prop :=
 ∀ n : ℕ, let P := n.primeFactors;
 Squarefree n → n % 1980 = 111 → ¬ (11 ∣ n) → P.card % 8 = 1 → 10 ^ 1440000 ≤ P.card →
 (∀ p ∈ P, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
 (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
 (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
 n % 27 = (9 * (P.card + 7) + 3) % 27 →
 ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
 (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
 let m := n / (p * q)
 let D := ∑ r ∈ m.primeFactors, m / r
 let A := m - D % m
 let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
 A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧
 m % 12 = 3 ∧ ¬ (9 ∣ m) ∧
 ((m % 8 = 7 ∧ A % 48 = 17) ∨ (m % 8 = 3 ∧ A % 48 = 41)) ∧
 Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
 p < A ^ 2 ∧ m < A ^ 3 ∧ 16 * q < m ∧ m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
 10 ^ 198000000 < L ∧ 30 * 10 ^ 198000000 < p ∧ 10 ^ 132000000 < A ∧ 10 ^ 330000000 < q ∧ 7 * 10 ^ 396000000 < m ∧ 210 * 10 ^ 924000000 < n ∧
 15 * q ^ 2 < m * p ∧ 15 * n ^ 2 < 8 * A ^ 15 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
 10 ^ (P.card - 1) < n ∧ 10 ^ L.primeFactors.card < L ∧ 2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
 (15333 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
 ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
 30 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ 5 ∣ L ∧ ¬ (7 ∣ L) ∧ 11 ∣ L ∧
 (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1) ∧ (∃ r ∈ m.primeFactors, r % 132 = 23) ∧
 13 ∣ L ∧ 17 ∣ L ∧ ¬ (13 ∣ n) ∧ ¬ (17 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 156 = 131) ∧ (∃ r ∈ m.primeFactors, r % 204 = 35) ∧ 2 * 10 ^ 8 ≤ L.primeFactors.card ∧ P.card - 2 ≤ L.divisors.card ∧
 (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧ 30 * L < p ∧ A * L < q ∧
 2 * m * L ≤ p * q ∧ 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2 ∧ 15 * L ^ 2 < 2 * A ^ 3 ∧
 Nat.Coprime n n.totient ∧ ¬ (19 ∣ L) ∧ 23 ∣ L ∧ ¬ (23 ∣ n) ∧ (∀ r ∈ m.primeFactors, r % 19 ≠ 1) ∧ (∃ r ∈ m.primeFactors, r % 276 = 47)) →
  False

def H4 : Prop :=
 ∀ n : ℕ, let P := n.primeFactors;
 Squarefree n → n % 1980 = 111 → ¬ (11 ∣ n) → P.card % 8 = 1 → 10 ^ 1440000 ≤ P.card →
 (∀ p ∈ P, p = 3 ∨ p % 60 = 11 ∨ p % 60 = 23 ∨ p % 60 = 47 ∨ p % 60 = 59) →
 (∀ p ∈ P, p * (p - 1) ∣ (n / p - 1)) →
 (∀ p ∈ P, ∀ q ∈ P, ¬ (p ∣ (q - 1))) →
 n % 27 = (9 * (P.card + 7) + 3) % 27 →
 ∑ p ∈ P, (1 / (p : ℚ)) - 1 / (n : ℚ) = 8 →
 (∃ p q : ℕ, p ∈ P ∧ q ∈ P ∧ p < q ∧ (∀ r ∈ P, r ≤ q) ∧ (∀ r ∈ P.erase q, r ≤ p) ∧
 let m := n / (p * q)
 let D := ∑ r ∈ m.primeFactors, m / r
 let A := m - D % m
 let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
 A * (p * q) + 1 = m * (p + q) ∧ D + A = 8 * m ∧
 m % 12 = 3 ∧ ¬ (9 ∣ m) ∧
 ((m % 8 = 7 ∧ A % 48 = 17) ∨ (m % 8 = 3 ∧ A % 48 = 41)) ∧
 Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
 p < A ^ 2 ∧ m < A ^ 3 ∧ 16 * q < m ∧ m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
 10 ^ 198000000 < L ∧ 30 * 10 ^ 198000000 < p ∧ 10 ^ 132000000 < A ∧ 10 ^ 330000000 < q ∧ 7 * 10 ^ 396000000 < m ∧ 210 * 10 ^ 924000000 < n ∧
 15 * q ^ 2 < m * p ∧ 15 * n ^ 2 < 8 * A ^ 15 ∧ (A * p - m) * (A * q - m) = m ^ 2 - A ∧
 10 ^ (P.card - 1) < n ∧ 10 ^ L.primeFactors.card < L ∧ 2 * L ∣ n - 1 ∧ ¬ (2 ∣ L) ∧ ¬ (3 ∣ L) ∧
 (15333 : ℚ) / 500 < ∑ d ∈ L.divisors, (1 / (d : ℚ)) ∧
 ((L : ℤ) ∣ (((m : ℤ) ^ 2 * ((q : ℤ) - p)) ^ 2 - (((A : ℤ) + m) ^ 2 - 4 * (m : ℤ) ^ 3))) ∧
 30 * A * ((q - p) / 2) ^ 2 < m ^ 2 ∧ 5 ∣ L ∧ ¬ (7 ∣ L) ∧ 11 ∣ L ∧
 (∃ r ∈ m.primeFactors, r % 60 = 11) ∧ (∀ r ∈ m.primeFactors, r % 7 ≠ 1) ∧ (∃ r ∈ m.primeFactors, r % 132 = 23) ∧
 13 ∣ L ∧ 17 ∣ L ∧ ¬ (13 ∣ n) ∧ ¬ (17 ∣ n) ∧ (∃ r ∈ m.primeFactors, r % 156 = 131) ∧ (∃ r ∈ m.primeFactors, r % 204 = 35) ∧ 2 * 10 ^ 8 ≤ L.primeFactors.card ∧ P.card - 2 ≤ L.divisors.card ∧
 (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧ 30 * L < p ∧ A * L < q ∧
 2 * m * L ≤ p * q ∧ 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2 ∧ 15 * L ^ 2 < 2 * A ^ 3 ∧
 Nat.Coprime n n.totient ∧ ¬ (19 ∣ L) ∧ ¬ (23 ∣ L) ∧ (∀ r ∈ m.primeFactors, r % 19 ≠ 1 ∧ r % 23 ≠ 1)) →
  False

lemma prime_dvd_finset_lcm_exists {α : Type*} {s : Finset α} {f : α → ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hdvd : p ∣ s.lcm f) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | @insert x t hx ih =>
    rw [Finset.lcm_insert] at hdvd
    have hmul : p ∣ f x * t.lcm f := dvd_trans hdvd (Nat.lcm_dvd_mul (f x) (t.lcm f))
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact ⟨x, Finset.mem_insert_self x t, h1⟩
    · obtain ⟨a, ha, hpa⟩ := ih h2
      exact ⟨a, Finset.mem_insert_of_mem ha, hpa⟩

lemma totient_eq_prod_primeFactors_sub_one {n : ℕ} (hn_sf : Squarefree n) :
    n.totient = ∏ r ∈ n.primeFactors, (r - 1) := by
  have hn0 : n ≠ 0 := hn_sf.ne_zero
  rw [Nat.totient_eq_prod_factorization hn0, Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun r hr => ?_
  have hr_pr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr_dvd : r ∣ n := Nat.dvd_of_mem_primeFactors hr
  have hnot_sq : ¬ (r ^ 2 ∣ n) := fun h =>
    hr_pr.ne_one (Nat.isUnit_iff.mp (hn_sf r (by simpa [pow_two] using h)))
  have hfac_ge : 1 ≤ n.factorization r :=
    Nat.Prime.dvd_iff_one_le_factorization hr_pr hn0 |>.mp hr_dvd
  have hfac_lt : n.factorization r < 2 := by
    by_contra hge
    push Not at hge
    exact hnot_sq (dvd_trans (pow_dvd_pow r hge) (Nat.ordProj_dvd n r))
  have hfac_eq : n.factorization r = 1 := by omega
  simp [hfac_eq]

lemma coprime_totient_of_nodvd {n : ℕ} (hn_sf : Squarefree n)
    (hnodvd : ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1))) :
    Nat.Coprime n n.totient := by
  have hn0 : n ≠ 0 := hn_sf.ne_zero
  rw [totient_eq_prod_primeFactors_sub_one hn_sf]
  refine Nat.coprime_of_dvd fun s hs hsn hsprod => ?_
  have hsP : s ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hs, hsn, hn0⟩
  obtain ⟨r, hrP, hsr⟩ := (hs.prime.dvd_finsetProd_iff _).mp hsprod
  exact hnodvd s hsP r hrP hsr

lemma upgrade_size_bounds {n m p q A L k : ℕ}
    (hn_eq : m * (p * q) = n)
    (hL_pow : 10 ^ L.primeFactors.card < L)
    (hK : 3 * k ≤ L.primeFactors.card)
    (hp_L : 30 * L < p)
    (hAL_q : A * L < q)
    (h15L2 : 15 * L ^ 2 < 2 * A ^ 3)
    (h15A3L2 : 15 * A ^ 3 * L ^ 2 < 2 * m ^ 2) :
    10 ^ (3 * k) < L ∧ 30 * 10 ^ (3 * k) < p ∧ 10 ^ (2 * k) < A ∧
    10 ^ (5 * k) < q ∧ 7 * 10 ^ (6 * k) < m ∧ 210 * 10 ^ (14 * k) < n := by
  have hL_gt : 10 ^ (3 * k) < L :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hK) hL_pow
  have hp_gt : 30 * 10 ^ (3 * k) < p :=
    lt_trans (Nat.mul_lt_mul_of_pos_left hL_gt (by norm_num)) hp_L
  have h10_6k_lt_L2 : 10 ^ (6 * k) < L ^ 2 := by
    have hpow : (10 ^ (3 * k)) ^ 2 = 10 ^ (6 * k) := by
      rw [← pow_mul]; ring_nf
    rw [← hpow]
    exact Nat.pow_lt_pow_left hL_gt (by norm_num)
  have hA_gt : 10 ^ (2 * k) < A := by
    have hpow : (10 ^ (2 * k)) ^ 3 = 10 ^ (6 * k) := by
      rw [← pow_mul]; ring_nf
    have h3 : (10 ^ (2 * k)) ^ 3 < A ^ 3 := by
      rw [hpow]
      have h2 : 2 * 10 ^ (6 * k) < 15 * L ^ 2 := by nlinarith
      have h4 : 2 * 10 ^ (6 * k) < 2 * A ^ 3 := lt_trans h2 h15L2
      omega
    by_contra hle
    push Not at hle
    have := Nat.pow_le_pow_left hle 3
    omega
  have hq_gt : 10 ^ (5 * k) < q := by
    have hpow : 10 ^ (5 * k) = 10 ^ (2 * k) * 10 ^ (3 * k) := by
      rw [← pow_add]; ring_nf
    rw [hpow]
    exact lt_trans (Nat.mul_lt_mul_of_lt_of_lt hA_gt hL_gt) hAL_q
  have hL_pos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hL_gt
  have h15L2_lt_2m : 15 * L ^ 2 < 2 * m := by
    have hpos : 0 < 15 * L ^ 2 := by positivity
    have hsq1 : (15 * L ^ 2) * (15 * L ^ 2) < (2 * A ^ 3) * (15 * L ^ 2) :=
      Nat.mul_lt_mul_of_pos_right h15L2 hpos
    have hsq2 : (2 * A ^ 3) * (15 * L ^ 2) = 2 * (15 * A ^ 3 * L ^ 2) := by ring
    have hsq3 : 2 * (15 * A ^ 3 * L ^ 2) < 2 * (2 * m ^ 2) :=
      Nat.mul_lt_mul_of_pos_left h15A3L2 (by norm_num)
    have hsq4 : (15 * L ^ 2) ^ 2 < (2 * m) ^ 2 := by
      have : (15 * L ^ 2) ^ 2 = (15 * L ^ 2) * (15 * L ^ 2) := by ring
      have : (2 * m) ^ 2 = 2 * (2 * m ^ 2) := by ring
      omega
    by_contra hle
    push Not at hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hm_gt : 7 * 10 ^ (6 * k) < m := by omega
  have hn_gt : 210 * 10 ^ (14 * k) < n := by
    have hpow : 210 * 10 ^ (14 * k) = (7 * 10 ^ (6 * k)) * (30 * 10 ^ (3 * k) * 10 ^ (5 * k)) := by
      have : 10 ^ (14 * k) = 10 ^ (6 * k) * (10 ^ (3 * k) * 10 ^ (5 * k)) := by
        rw [← pow_add, ← pow_add]; ring_nf
      calc 210 * 10 ^ (14 * k)
          = 210 * (10 ^ (6 * k) * (10 ^ (3 * k) * 10 ^ (5 * k))) := by rw [this]
        _ = (7 * 10 ^ (6 * k)) * (30 * 10 ^ (3 * k) * 10 ^ (5 * k)) := by ring
    rw [hpow, ← hn_eq]
    exact Nat.mul_lt_mul_of_lt_of_lt hm_gt (Nat.mul_lt_mul_of_lt_of_lt hp_gt hq_gt)
  exact ⟨hL_gt, hp_gt, hA_gt, hq_gt, hm_gt, hn_gt⟩

lemma of_nineteen_dvd_L {n m L : ℕ} (hn0 : n ≠ 0)
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) (hL2 : 2 * L ∣ n - 1)
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (h19L : 19 ∣ L) : ¬ (19 ∣ n) ∧ ∃ r ∈ m.primeFactors, r % 228 = 191 := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have h19n1 : 19 ∣ n - 1 := dvd_trans h19L (dvd_trans (dvd_mul_left L 2) hL2)
  have hnot19n : ¬ (19 ∣ n) := by obtain ⟨t, ht⟩ := h19n1; omega
  have h19lcm : 19 ∣ m.primeFactors.lcm (fun r => (r - 1) / 2) := by rwa [← hL]
  obtain ⟨r, hrm, h19r⟩ := prime_dvd_finset_lcm_exists (by decide : Nat.Prime 19) h19lcm
  have hr228 : r % 228 = 191 := by
    obtain ⟨t, ht⟩ := h19r
    rcases hprimes r (hm_sub hrm) with rfl | h11 | h23 | h47 | h59 <;> omega
  exact ⟨hnot19n, r, hrm, hr228⟩

lemma of_not_nineteen_dvd_L {n m L : ℕ}
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (hnot19L : ¬ (19 ∣ L)) : ∀ r ∈ m.primeFactors, r % 19 ≠ 1 := by
  intro r hrm h19
  apply hnot19L
  rw [hL]
  have h19r : 19 ∣ (r - 1) / 2 := by
    have hro : r % 2 = 1 := by rcases hprimes r (hm_sub hrm) with rfl | h11 | h23 | h47 | h59 <;> omega
    exact ⟨(r - 1) / 38, by omega⟩
  exact dvd_trans h19r (Finset.dvd_lcm hrm)

lemma of_twentythree_dvd_L {n m L : ℕ} (hn0 : n ≠ 0)
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2)) (hL2 : 2 * L ∣ n - 1)
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (h23L : 23 ∣ L) : ¬ (23 ∣ n) ∧ ∃ r ∈ m.primeFactors, r % 276 = 47 := by
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have h23n1 : 23 ∣ n - 1 := dvd_trans h23L (dvd_trans (dvd_mul_left L 2) hL2)
  have hnot23n : ¬ (23 ∣ n) := by obtain ⟨t, ht⟩ := h23n1; omega
  have h23lcm : 23 ∣ m.primeFactors.lcm (fun r => (r - 1) / 2) := by rwa [← hL]
  obtain ⟨r, hrm, h23r⟩ := prime_dvd_finset_lcm_exists (by decide : Nat.Prime 23) h23lcm
  have hr276 : r % 276 = 47 := by
    obtain ⟨t, ht⟩ := h23r
    rcases hprimes r (hm_sub hrm) with rfl | h11 | h23 | h47 | h59 <;> omega
  exact ⟨hnot23n, r, hrm, hr276⟩

lemma of_not_twentythree_dvd_L {n m L : ℕ}
    (hL : L = m.primeFactors.lcm (fun r => (r - 1) / 2))
    (hm_sub : m.primeFactors ⊆ n.primeFactors)
    (hprimes : ∀ r ∈ n.primeFactors, r = 3 ∨ r % 60 = 11 ∨ r % 60 = 23 ∨ r % 60 = 47 ∨ r % 60 = 59)
    (hnot23L : ¬ (23 ∣ L)) : ∀ r ∈ m.primeFactors, r % 23 ≠ 1 := by
  intro r hrm h23
  apply hnot23L
  rw [hL]
  have h23r : 23 ∣ (r - 1) / 2 := by
    have hro : r % 2 = 1 := by rcases hprimes r (hm_sub hrm) with rfl | h11 | h23 | h47 | h59 <;> omega
    exact ⟨(r - 1) / 46, by omega⟩
  exact dvd_trans h23r (Finset.dvd_lcm hrm)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro hH1 hH2 hH3 hH4 n
  dsimp only
  intro hn_sf hn_mod hnot11n hcard8 hcardE hprimes hgiuga hnodvd hn27 hsum hex
  obtain ⟨p, q, hp_mem, hq_mem, hpq, hmax_q, hmax_p, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14, hc15, hc16, hc17, hc18, hc19, hc20, hc21, hL_pow, hL2, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hL_card, hc42, hc43, hp_L, hAL_q, hc46, h15A3L2, h15L2⟩ := hex
  set m := n / (p * q)
  set D := ∑ r ∈ m.primeFactors, m / r
  set A := m - D % m
  set L := m.primeFactors.lcm (fun r => (r - 1) / 2)
  have hn0 : n ≠ 0 := hn_sf.ne_zero
  have hp_pr : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hq_pr : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem
  have hpq_dvd : p * q ∣ n :=
    ((Nat.coprime_primes hp_pr hq_pr).mpr (ne_of_lt hpq)).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hq_mem)
  have hn_eq : m * (p * q) = n := Nat.div_mul_cancel hpq_dvd
  have hm_dvd_n : m ∣ n := ⟨p * q, hn_eq.symm⟩
  have hm_sub : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hm_dvd_n hn0
  have hK : 3 * 66000000 ≤ L.primeFactors.card :=
    le_trans (by norm_num) hL_card
  have hsz := upgrade_size_bounds hn_eq hL_pow hK hp_L hAL_q h15L2 h15A3L2
  have hL_up : 10 ^ 198000000 < L := by
    simpa only [show 3 * 66000000 = 198000000 by norm_num] using hsz.1
  have hp_up : 30 * 10 ^ 198000000 < p := by
    simpa only [show 3 * 66000000 = 198000000 by norm_num] using hsz.2.1
  have hA_up : 10 ^ 132000000 < A := by
    simpa only [show 2 * 66000000 = 132000000 by norm_num] using hsz.2.2.1
  have hq_up : 10 ^ 330000000 < q := by
    simpa only [show 5 * 66000000 = 330000000 by norm_num] using hsz.2.2.2.1
  have hm_up : 7 * 10 ^ 396000000 < m := by
    simpa only [show 6 * 66000000 = 396000000 by norm_num] using hsz.2.2.2.2.1
  have hn_up : 210 * 10 ^ 924000000 < n := by
    simpa only [show 14 * 66000000 = 924000000 by norm_num] using hsz.2.2.2.2.2
  have hcop_ntot : Nat.Coprime n n.totient := coprime_totient_of_nodvd hn_sf hnodvd
  by_cases h19L : 19 ∣ L
  · obtain ⟨hnot19n, hwit19⟩ := of_nineteen_dvd_L hn0 rfl hL2 hm_sub hprimes h19L
    by_cases h23L : 23 ∣ L
    · obtain ⟨hnot23n, hwit23⟩ := of_twentythree_dvd_L hn0 rfl hL2 hm_sub hprimes h23L
      exact hH1 n hn_sf hn_mod hnot11n hcard8 hcardE hprimes hgiuga hnodvd hn27 hsum
        ⟨p, q, hp_mem, hq_mem, hpq, hmax_q, hmax_p, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hL_up, hp_up, hA_up, hq_up, hm_up, hn_up, hc18, hc19, hc20, hc21, hL_pow, hL2, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hL_card, hc42, hc43, hp_L, hAL_q, hc46, h15A3L2, h15L2,
          hcop_ntot, h19L, h23L, hnot19n, hnot23n, hwit19, hwit23⟩
    · have hno23 := of_not_twentythree_dvd_L rfl hm_sub hprimes h23L
      exact hH2 n hn_sf hn_mod hnot11n hcard8 hcardE hprimes hgiuga hnodvd hn27 hsum
        ⟨p, q, hp_mem, hq_mem, hpq, hmax_q, hmax_p, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hL_up, hp_up, hA_up, hq_up, hm_up, hn_up, hc18, hc19, hc20, hc21, hL_pow, hL2, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hL_card, hc42, hc43, hp_L, hAL_q, hc46, h15A3L2, h15L2,
          hcop_ntot, h19L, h23L, hnot19n, hwit19, hno23⟩
  · have hno19 := of_not_nineteen_dvd_L rfl hm_sub hprimes h19L
    by_cases h23L : 23 ∣ L
    · obtain ⟨hnot23n, hwit23⟩ := of_twentythree_dvd_L hn0 rfl hL2 hm_sub hprimes h23L
      exact hH3 n hn_sf hn_mod hnot11n hcard8 hcardE hprimes hgiuga hnodvd hn27 hsum
        ⟨p, q, hp_mem, hq_mem, hpq, hmax_q, hmax_p, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hL_up, hp_up, hA_up, hq_up, hm_up, hn_up, hc18, hc19, hc20, hc21, hL_pow, hL2, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hL_card, hc42, hc43, hp_L, hAL_q, hc46, h15A3L2, h15L2,
          hcop_ntot, h19L, h23L, hnot23n, hno19, hwit23⟩
    · have hno23 := of_not_twentythree_dvd_L rfl hm_sub hprimes h23L
      exact hH4 n hn_sf hn_mod hnot11n hcard8 hcardE hprimes hgiuga hnodvd hn27 hsum
        ⟨p, q, hp_mem, hq_mem, hpq, hmax_q, hmax_p, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hL_up, hp_up, hA_up, hq_up, hm_up, hn_up, hc18, hc19, hc20, hc21, hL_pow, hL2, hc24, hc25, hc26, hc27, hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hc38, hc39, hc40, hL_card, hc42, hc43, hp_L, hAL_q, hc46, h15A3L2, h15L2,
          hcop_ntot, h19L, h23L, fun r hr => ⟨hno19 r hr, hno23 r hr⟩⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1
