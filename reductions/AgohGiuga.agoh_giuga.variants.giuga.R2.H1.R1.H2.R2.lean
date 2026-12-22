import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1

/-!
# Cyclic-totient and 7-adic / 11-adic Carmichael-exponent reduction of R2.H1.R1.H2

Reduction `AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H2.R2`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R2

open AgohGiuga
open scoped BigOperators Nat

def H1 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → 3 ∣ n → ¬ (5 ∣ n) →
    n % 36 = 21 →
    100000 ≤ n.primeFactors.card →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    4 ≤ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (∀ p ∈ n.primeFactors, p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 2 ≤ k ∧ 2 ∣ k ∧
      n.primeFactors.card % 8 = (k + 1) % 8 ∧
      (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = (k + 1) % 4 ∧
      n % 27 = (9 * (k + n.primeFactors.card - 1) + 3) % 27 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) →
    let Λ := n.primeFactors.lcm (fun p => p - 1)
    Λ ∣ n - 1 → Λ ∣ n.totient → 2 ∣ Λ → Nat.Coprime n Λ →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    n.primeFactors.card ≤ (Λ / 2).divisors.card →
    (∀ p ∈ n.primeFactors, p ≤ Λ + 1) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    7 ∣ Λ → n % 14 = 1 → ¬ (7 ∣ n) → 7 ∣ n.totient → (∃ p ∈ n.primeFactors, p % 14 = 1) →
    11 ∣ Λ → n % 22 = 1 → ¬ (11 ∣ n) → 11 ∣ n.totient → (∃ p ∈ n.primeFactors, p % 22 = 1) →
    False

def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → 3 ∣ n → ¬ (5 ∣ n) →
    n % 36 = 21 →
    100000 ≤ n.primeFactors.card →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    4 ≤ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (∀ p ∈ n.primeFactors, p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 2 ≤ k ∧ 2 ∣ k ∧
      n.primeFactors.card % 8 = (k + 1) % 8 ∧
      (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = (k + 1) % 4 ∧
      n % 27 = (9 * (k + n.primeFactors.card - 1) + 3) % 27 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) →
    let Λ := n.primeFactors.lcm (fun p => p - 1)
    Λ ∣ n - 1 → Λ ∣ n.totient → 2 ∣ Λ → Nat.Coprime n Λ →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    n.primeFactors.card ≤ (Λ / 2).divisors.card →
    (∀ p ∈ n.primeFactors, p ≤ Λ + 1) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    7 ∣ Λ → n % 14 = 1 → ¬ (7 ∣ n) → 7 ∣ n.totient → (∃ p ∈ n.primeFactors, p % 14 = 1) →
    ¬ (11 ∣ Λ) → ¬ (11 ∣ n.totient) → (∀ p ∈ n.primeFactors, p % 11 ≠ 1) →
    False

def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → 3 ∣ n → ¬ (5 ∣ n) →
    n % 36 = 21 →
    100000 ≤ n.primeFactors.card →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    4 ≤ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (∀ p ∈ n.primeFactors, p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 2 ≤ k ∧ 2 ∣ k ∧
      n.primeFactors.card % 8 = (k + 1) % 8 ∧
      (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = (k + 1) % 4 ∧
      n % 27 = (9 * (k + n.primeFactors.card - 1) + 3) % 27 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) →
    let Λ := n.primeFactors.lcm (fun p => p - 1)
    Λ ∣ n - 1 → Λ ∣ n.totient → 2 ∣ Λ → Nat.Coprime n Λ →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    n.primeFactors.card ≤ (Λ / 2).divisors.card →
    (∀ p ∈ n.primeFactors, p ≤ Λ + 1) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    ¬ (7 ∣ Λ) → ¬ (7 ∣ n.totient) → (∀ p ∈ n.primeFactors, p % 7 ≠ 1) →
    11 ∣ Λ → n % 22 = 1 → ¬ (11 ∣ n) → 11 ∣ n.totient → (∃ p ∈ n.primeFactors, p % 22 = 1) →
    False

def H4 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n → 3 ∣ n → ¬ (5 ∣ n) →
    n % 36 = 21 →
    100000 ≤ n.primeFactors.card →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    4 ≤ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (∀ p ∈ n.primeFactors, p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k : ℕ, 2 ≤ k ∧ 2 ∣ k ∧
      n.primeFactors.card % 8 = (k + 1) % 8 ∧
      (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = (k + 1) % 4 ∧
      n % 27 = (9 * (k + n.primeFactors.card - 1) + 3) % 27 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) →
    let Λ := n.primeFactors.lcm (fun p => p - 1)
    Λ ∣ n - 1 → Λ ∣ n.totient → 2 ∣ Λ → Nat.Coprime n Λ →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    n.primeFactors.card ≤ (Λ / 2).divisors.card →
    (∀ p ∈ n.primeFactors, p ≤ Λ + 1) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    ¬ (7 ∣ Λ) → ¬ (7 ∣ n.totient) → (∀ p ∈ n.primeFactors, p % 7 ≠ 1) →
    ¬ (11 ∣ Λ) → ¬ (11 ∣ n.totient) → (∀ p ∈ n.primeFactors, p % 11 ≠ 1) →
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

lemma r2_lcm_mod7_11_split {n : ℕ} (hcomp : n.Composite) (hsqf : Squarefree n) (hodd : Odd n)
    (hdiv : ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1))
    (hnorm : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) :
    let Λ := n.primeFactors.lcm (fun p => p - 1)
    Λ ∣ n - 1 ∧ Λ ∣ n.totient ∧ 2 ∣ Λ ∧ Nat.Coprime n Λ ∧
    Nat.Coprime n n.totient ∧ 2 ^ n.primeFactors.card ∣ n.totient ∧
    n.primeFactors.card ≤ (Λ / 2).divisors.card ∧
    (∀ p ∈ n.primeFactors, p ≤ Λ + 1) ∧
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) ∧
    ((7 ∣ Λ ∧ n % 14 = 1 ∧ ¬ (7 ∣ n) ∧ 7 ∣ n.totient ∧ (∃ p ∈ n.primeFactors, p % 14 = 1)) ∨
     (¬ (7 ∣ Λ) ∧ ¬ (7 ∣ n.totient) ∧ (∀ p ∈ n.primeFactors, p % 7 ≠ 1))) ∧
    ((11 ∣ Λ ∧ n % 22 = 1 ∧ ¬ (11 ∣ n) ∧ 11 ∣ n.totient ∧ (∃ p ∈ n.primeFactors, p % 22 = 1)) ∨
     (¬ (11 ∣ Λ) ∧ ¬ (11 ∣ n.totient) ∧ (∀ p ∈ n.primeFactors, p % 11 ≠ 1))) := by
  dsimp only
  set Λ := n.primeFactors.lcm (fun p => p - 1)
  have hn2 : 2 ≤ n := hcomp.1
  have hn0 : 0 < n := by omega
  have hK : ∀ p ∈ n.primeFactors, p - 1 ∣ n - 1 := by
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn0 hpd) hpp.pos
    have hdivp : p - 1 ∣ n / p - 1 := dvd_trans (dvd_mul_left (p - 1) p) (hdiv p hp)
    have hident : n - 1 = p * (n / p - 1) + (p - 1) := by
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
      zify [hpp.one_le, hge1, hn0]
      have hmulZ : (p : ℤ) * ((n / p : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hmul
      linarith
    rw [hident]; exact dvd_add (dvd_mul_of_dvd_right hdivp p) dvd_rfl
  have hΛ_pos : 0 < Λ := by
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, 0 < p - 1) → 0 < s.lcm (fun p => p - 1) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hs
        rw [Finset.lcm_insert]
        exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero
          (hs a (Finset.mem_insert_self a t)).ne'
          (ih fun p hp => hs p (Finset.mem_insert_of_mem hp)).ne')
    exact haux n.primeFactors fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hΛ_dvd : Λ ∣ n - 1 := Finset.lcm_dvd hK
  have htot_eq : n.totient = ∏ p ∈ n.primeFactors, (p - 1) := totient_eq_prod_of_sqf hn0.ne' hsqf
  have hΛ_tot : Λ ∣ n.totient := by
    rw [htot_eq]
    exact Finset.lcm_dvd fun p hp => Finset.dvd_prod_of_mem (fun q => q - 1) hp
  have h2Λ : 2 ∣ Λ := by
    obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
    have hpo : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    exact dvd_trans (by rcases hpo with ⟨t, ht⟩; exact ⟨t, by omega⟩) (Finset.dvd_lcm hp)
  have hcop_nΛ : Nat.Coprime n Λ := by
    refine Nat.coprime_of_dvd fun r hr hrn hrΛ => ?_
    have hrn1 : r ∣ n - 1 := dvd_trans hrΛ hΛ_dvd
    have hadd : n - 1 + 1 = n := Nat.sub_add_cancel hn0
    exact hr.not_dvd_one ((Nat.dvd_add_right hrn1).mp (hadd.symm ▸ hrn))
  have hcop_ntot : Nat.Coprime n n.totient := by
    rw [htot_eq]
    refine Nat.coprime_of_dvd fun r hr hrn hrtot => ?_
    have hrm : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0.ne'⟩
    obtain ⟨q, hqm, hrq⟩ := (hr.prime.dvd_finsetProd_iff _).mp hrtot
    exact hnorm r hrm q hqm hrq
  have h2pow : 2 ^ n.primeFactors.card ∣ n.totient := by
    rw [htot_eq]
    have haux : ∀ s : Finset ℕ, (∀ p ∈ s, 2 ∣ p - 1) → 2 ^ s.card ∣ ∏ p ∈ s, (p - 1) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hs
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact mul_dvd_mul (hs a (Finset.mem_insert_self a t))
          (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
    exact haux n.primeFactors fun p hp => by
      rcases hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp) with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hΛ2_ne : Λ / 2 ≠ 0 := by rcases h2Λ with ⟨t, ht⟩; omega
  have hcard_div : n.primeFactors.card ≤ (Λ / 2).divisors.card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / 2) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨?_, hΛ2_ne⟩
      have hpo : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have hpd : p - 1 ∣ Λ := Finset.dvd_lcm hp
      rcases hpo with ⟨a, ha⟩; rcases h2Λ with ⟨b, hb⟩
      have h1 : 2 * a ∣ 2 * b := by
        have ha1 : p - 1 = 2 * a := by omega
        rwa [ha1, hb] at hpd
      have h2 : a ∣ b := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h1
      have ha_eq : (p - 1) / 2 = a := by omega
      have hb_eq : Λ / 2 = b := by omega
      dsimp only; rwa [ha_eq, hb_eq]
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_coe] at hp₁ hp₂; dsimp only at heq
      have h1 : Odd p₁ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp₁)
      have h2 : Odd p₂ := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp₂)
      rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩; omega
  have hp_le : ∀ p ∈ n.primeFactors, p ≤ Λ + 1 := by
    intro p hp
    have hle := Nat.le_of_dvd hΛ_pos (Finset.dvd_lcm hp)
    have := (Nat.prime_of_mem_primeFactors hp).one_le; omega
  have hp2_sub : ∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p := by
    intro p hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hsub : n - p = p * (n / p - 1) := by
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
      rw [Nat.mul_sub_left_distrib, hmul, mul_one]
    rw [hsub, sq, mul_assoc]
    exact Nat.mul_dvd_mul_left p (hdiv p hp)
  have h7split : (7 ∣ Λ ∧ n % 14 = 1 ∧ ¬ (7 ∣ n) ∧ 7 ∣ n.totient ∧ (∃ p ∈ n.primeFactors, p % 14 = 1)) ∨
      (¬ (7 ∣ Λ) ∧ ¬ (7 ∣ n.totient) ∧ (∀ p ∈ n.primeFactors, p % 7 ≠ 1)) := by
    by_cases h7Λ : 7 ∣ Λ
    · left
      have h14 : 14 ∣ Λ := (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2Λ h7Λ
      have hn14 : n % 14 = 1 := by rcases dvd_trans h14 hΛ_dvd with ⟨t, ht⟩; omega
      have hnot7n : ¬ (7 ∣ n) := fun h7n =>
        (by decide : Nat.Prime 7).not_dvd_one (hcop_nΛ.gcd_eq_one ▸ Nat.dvd_gcd h7n h7Λ)
      have h7tot : 7 ∣ n.totient := dvd_trans h7Λ hΛ_tot
      have hex14 : ∃ p ∈ n.primeFactors, p % 14 = 1 := by
        obtain ⟨p, hp, h7p⟩ := prime_dvd_finset_lcm (by decide : Nat.Prime 7) h7Λ
        have hpo : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        rcases hpo with ⟨a, ha⟩; rcases h7p with ⟨b, hb⟩; exact ⟨p, hp, by omega⟩
      exact ⟨h7Λ, hn14, hnot7n, h7tot, hex14⟩
    · right
      have hnot7tot : ¬ (7 ∣ n.totient) := by
        rw [htot_eq]; intro h7tot
        obtain ⟨q, hqm, h7q⟩ := ((by decide : Nat.Prime 7).prime.dvd_finsetProd_iff _).mp h7tot
        exact h7Λ (dvd_trans h7q (Finset.dvd_lcm hqm))
      refine ⟨h7Λ, hnot7tot, fun p hp hmod => h7Λ (dvd_trans ⟨(p - 1) / 7, by omega⟩ (Finset.dvd_lcm hp))⟩
  have h11split : (11 ∣ Λ ∧ n % 22 = 1 ∧ ¬ (11 ∣ n) ∧ 11 ∣ n.totient ∧ (∃ p ∈ n.primeFactors, p % 22 = 1)) ∨
      (¬ (11 ∣ Λ) ∧ ¬ (11 ∣ n.totient) ∧ (∀ p ∈ n.primeFactors, p % 11 ≠ 1)) := by
    by_cases h11Λ : 11 ∣ Λ
    · left
      have h22 : 22 ∣ Λ := (by decide : Nat.Coprime 2 11).mul_dvd_of_dvd_of_dvd h2Λ h11Λ
      have hn22 : n % 22 = 1 := by rcases dvd_trans h22 hΛ_dvd with ⟨t, ht⟩; omega
      have hnot11n : ¬ (11 ∣ n) := fun h11n =>
        (by decide : Nat.Prime 11).not_dvd_one (hcop_nΛ.gcd_eq_one ▸ Nat.dvd_gcd h11n h11Λ)
      have h11tot : 11 ∣ n.totient := dvd_trans h11Λ hΛ_tot
      have hex22 : ∃ p ∈ n.primeFactors, p % 22 = 1 := by
        obtain ⟨p, hp, h11p⟩ := prime_dvd_finset_lcm (by decide : Nat.Prime 11) h11Λ
        have hpo : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        rcases hpo with ⟨a, ha⟩; rcases h11p with ⟨b, hb⟩; exact ⟨p, hp, by omega⟩
      exact ⟨h11Λ, hn22, hnot11n, h11tot, hex22⟩
    · right
      have hnot11tot : ¬ (11 ∣ n.totient) := by
        rw [htot_eq]; intro h11tot
        obtain ⟨q, hqm, h11q⟩ := ((by decide : Nat.Prime 11).prime.dvd_finsetProd_iff _).mp h11tot
        exact h11Λ (dvd_trans h11q (Finset.dvd_lcm hqm))
      refine ⟨h11Λ, hnot11tot, fun p hp hmod => h11Λ (dvd_trans ⟨(p - 1) / 11, by omega⟩ (Finset.dvd_lcm hp))⟩
  exact ⟨hΛ_dvd, hΛ_tot, h2Λ, hcop_nΛ, hcop_ntot, h2pow, hcard_div, hp_le, hp2_sub, h7split, h11split⟩


theorem main : H1 → H2 → H3 → H4 →
    OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1.H2]
  intro n hcomp hsqf hodd h3n h5n hn36 hcard hex4 h4r3 hr3ge4 hmod30 hdiv hnorm hex
  obtain ⟨hΛ_dvd, hΛ_tot, h2Λ, hcop_nΛ, hcop_ntot, h2pow, hcard_div, hp_le, hp2_sub, h7split, h11split⟩ :=
    r2_lcm_mod7_11_split hcomp hsqf hodd hdiv hnorm
  rcases h7split with ⟨h7Λ, hn14, hnot7n, h7tot, hex14⟩ | ⟨h7Λ, hnot7tot, hno7⟩
  · rcases h11split with ⟨h11Λ, hn22, hnot11n, h11tot, hex22⟩ | ⟨h11Λ, hnot11tot, hno11⟩
    · exact h1 n hcomp hsqf hodd h3n h5n hn36 hcard hex4 h4r3 hr3ge4 hmod30 hdiv hnorm hex hΛ_dvd hΛ_tot h2Λ hcop_nΛ hcop_ntot h2pow hcard_div hp_le hp2_sub h7Λ hn14 hnot7n h7tot hex14 h11Λ hn22 hnot11n h11tot hex22
    · exact h2 n hcomp hsqf hodd h3n h5n hn36 hcard hex4 h4r3 hr3ge4 hmod30 hdiv hnorm hex hΛ_dvd hΛ_tot h2Λ hcop_nΛ hcop_ntot h2pow hcard_div hp_le hp2_sub h7Λ hn14 hnot7n h7tot hex14 h11Λ hnot11tot hno11
  · rcases h11split with ⟨h11Λ, hn22, hnot11n, h11tot, hex22⟩ | ⟨h11Λ, hnot11tot, hno11⟩
    · exact h3 n hcomp hsqf hodd h3n h5n hn36 hcard hex4 h4r3 hr3ge4 hmod30 hdiv hnorm hex hΛ_dvd hΛ_tot h2Λ hcop_nΛ hcop_ntot h2pow hcard_div hp_le hp2_sub h7Λ hnot7tot hno7 h11Λ hn22 hnot11n h11tot hex22
    · exact h4 n hcomp hsqf hodd h3n h5n hn36 hcard hex4 h4r3 hr3ge4 hmod30 hdiv hnorm hex hΛ_dvd hΛ_tot h2Λ hcop_nΛ hcop_ntot h2pow hcard_div hp_le hp2_sub h7Λ hnot7tot hno7 h11Λ hnot11tot hno11

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R2
