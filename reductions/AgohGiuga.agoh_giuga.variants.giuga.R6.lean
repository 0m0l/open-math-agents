import FormalConjectures.Wikipedia.AgohGiuga

/-!
# Cyclic-totient and 7-adic / 3-adic reduction of the Agoh-Giuga conjecture

Reduction `AgohGiuga.agoh_giuga.variants.giuga.R6`.

Every counterexample `n` to the Agoh-Giuga conjecture is a cyclic Carmichael-Giuga number:
we prove unconditionally that `n.totient = ∏ p ∈ n.primeFactors, (p - 1)`,
`Nat.Coprime n n.totient`, `2 ^ n.primeFactors.card ∣ n.totient`,
`Λ ∣ n.totient` (where `Λ = n.primeFactors.lcm (fun p => p - 1)`), and
`∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p`.

We then split the conjecture into four 7-adic / 3-adic regimes:
- `H1`: `7 ∣ n`, forcing `n % 294 = 7`, `¬ (7 ∣ n.totient)`, and `∀ p ∈ n.primeFactors, p % 7 ≠ 1`.
- `H2`: `7 ∣ Λ`, forcing `7 ∣ n.totient`, `¬ (7 ∣ n)`, `n % 14 = 1`, and
  `∃ p ∈ n.primeFactors, p % 14 = 1`.
- `H3`: `¬ (7 ∣ n)`, `¬ (7 ∣ Λ)`, and `3 ∣ n`, forcing `¬ (7 ∣ n.totient)`, `n % 18 = 3`,
  `¬ (3 ∣ n.totient)`, and `∀ p ∈ n.primeFactors, p = 3 ∨ p % 3 = 2`.
- `H4`: `¬ (7 ∣ n)`, `¬ (7 ∣ Λ)`, and `¬ (3 ∣ n)`, forcing `¬ (7 ∣ n.totient)` and
  `∀ p ∈ n.primeFactors, 5 ≤ p ∧ p % 7 ≠ 0 ∧ p % 7 ≠ 1`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R6

open AgohGiuga
open scoped Nat

def H1 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    (∃ k Λ : ℕ,
      1 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      Λ = n.primeFactors.lcm (fun p => p - 1) ∧
      Λ ∣ n - 1 ∧ Λ ∣ n.totient ∧ 2 ∣ Λ ∧ Nat.Coprime n Λ ∧
      7 ∣ n ∧ n % 294 = 7 ∧ ¬ (7 ∣ n.totient) ∧ (∀ p ∈ n.primeFactors, p % 7 ≠ 1)) →
    False

def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    (∃ k Λ : ℕ,
      1 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      Λ = n.primeFactors.lcm (fun p => p - 1) ∧
      Λ ∣ n - 1 ∧ Λ ∣ n.totient ∧ 2 ∣ Λ ∧ Nat.Coprime n Λ ∧
      7 ∣ Λ ∧ 7 ∣ n.totient ∧ ¬ (7 ∣ n) ∧ n % 14 = 1 ∧ (∃ p ∈ n.primeFactors, p % 14 = 1)) →
    False

def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    (∃ k Λ : ℕ,
      1 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      Λ = n.primeFactors.lcm (fun p => p - 1) ∧
      Λ ∣ n - 1 ∧ Λ ∣ n.totient ∧ 2 ∣ Λ ∧ Nat.Coprime n Λ ∧
      ¬ (7 ∣ n) ∧ ¬ (7 ∣ Λ) ∧ ¬ (7 ∣ n.totient) ∧
      (∀ p ∈ n.primeFactors, p % 7 ≠ 0 ∧ p % 7 ≠ 1) ∧
      3 ∣ n ∧ n % 18 = 3 ∧ ¬ (3 ∣ n.totient) ∧ (∀ p ∈ n.primeFactors, p = 3 ∨ p % 3 = 2)) →
    False

def H4 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    (∃ k Λ : ℕ,
      1 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      Λ = n.primeFactors.lcm (fun p => p - 1) ∧
      Λ ∣ n - 1 ∧ Λ ∣ n.totient ∧ 2 ∣ Λ ∧ Nat.Coprime n Λ ∧
      ¬ (7 ∣ n) ∧ ¬ (7 ∣ Λ) ∧ ¬ (7 ∣ n.totient) ∧
      ¬ (3 ∣ n) ∧ (∀ p ∈ n.primeFactors, 5 ≤ p ∧ p % 7 ≠ 0 ∧ p % 7 ≠ 1)) →
    False

/- ### Section 1: Prime direction and power sums modulo p -/

lemma prime_dvd_sum_pow (p : ℕ) (hp : p.Prime) :
    p ∣ 1 + ∑ i ∈ Finset.Ioo 0 p, i ^ (p - 1 : ℕ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hsum : ∑ i ∈ Finset.Ioo 0 p, ((i ^ (p - 1 : ℕ) : ℕ) : ZMod p) =
      ∑ _i ∈ Finset.Ioo 0 p, (1 : ZMod p) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Nat.cast_pow]
    rw [Finset.mem_Ioo] at hi
    have hi0 : (i : ZMod p) ≠ 0 := by
      intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd hi.1 h) (not_le_of_gt hi.2)
    exact ZMod.pow_card_sub_one_eq_one hi0
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioo, Nat.sub_zero]
  rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le hp.one_le, ZMod.natCast_self]

lemma sum_pow_zmod_eq_zero_of_not_dvd {p k : ℕ} [Fact p.Prime] (hk : ¬ (p - 1 ∣ k)) :
    ∑ x : ZMod p, x ^ k = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hgk_ne : (g : ZMod p) ^ k ≠ 1 := by
    intro h
    have h1 : g ^ k = 1 := by
      ext
      simpa [Units.val_pow_eq_pow_val] using h
    rw [← orderOf_dvd_iff_pow_eq_one, hord] at h1
    exact hk h1
  have hmul : (g : ZMod p) ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
    rw [Finset.mul_sum]
    have hbij : ∑ x : ZMod p, ((g : ZMod p) * x) ^ k = ∑ x : ZMod p, x ^ k := by
      refine Fintype.sum_bijective (fun x : ZMod p => (g : ZMod p) * x) ?_ _ _ (fun _ => rfl)
      exact (Units.mulLeft g).bijective
    simpa [mul_pow] using hbij
  have hsub : ((g : ZMod p) ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hgk_ne)

lemma sum_pow_zmod_eq_neg_one_of_dvd {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k) (hk : p - 1 ∣ k) :
    ∑ x : ZMod p, x ^ k = -1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨m, rfl⟩ := hk
  have hterm : ∀ x : ZMod p, x ^ ((p - 1) * m) = if x = 0 then 0 else 1 := by
    intro x
    split_ifs with hx
    · subst hx
      exact zero_pow (Nat.ne_of_gt hk0)
    · rw [pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (fun x : ZMod p => ¬ x = 0)).card = p - 1 := by
    have h1 : Finset.univ.filter (fun x : ZMod p => ¬ x = 0) = Finset.univ.erase (0 : ZMod p) := by
      ext x
      simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hcard, Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]

lemma sum_range_pow_zmod_mul (q p k : ℕ) :
    ((∑ i ∈ Finset.range (q * p), i ^ k : ℕ) : ZMod p) =
      (q : ZMod p) * ∑ r ∈ Finset.range p, (r : ZMod p) ^ k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, Nat.cast_add, ih]
    have hblock : ((∑ r ∈ Finset.range p, (q * p + r) ^ k : ℕ) : ZMod p) =
        ∑ r ∈ Finset.range p, (r : ZMod p) ^ k := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast
      rw [ZMod.natCast_self, mul_zero, zero_add]
    rw [hblock]
    push_cast
    ring

lemma sum_range_eq_sum_univ_zmod {p k : ℕ} [Fact p.Prime] :
    ∑ r ∈ Finset.range p, (r : ZMod p) ^ k = ∑ x : ZMod p, x ^ k := by
  refine Finset.sum_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have ha' : (a : ZMod p).val = a := ZMod.val_natCast_of_lt ha
    have hb' : (b : ZMod p).val = b := ZMod.val_natCast_of_lt hb
    rw [← ha', ← hb', hab]
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr x.val_lt, ZMod.natCast_zmod_val x⟩
  · intro _ _; rfl

lemma sum_Ioo_eq_sum_range_pow {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    ∑ i ∈ Finset.Ioo 0 n, i ^ k = ∑ i ∈ Finset.range n, i ^ k := by
  have hset : Finset.range n = insert 0 (Finset.Ioo 0 n) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    omega
  rw [hset, Finset.sum_insert (by simp), zero_pow (Nat.ne_of_gt hk), zero_add]

/- ### Section 2: Giuga-Carmichael characterization and normal-set property -/

lemma strongGiuga_korselt_and_giuga {n : ℕ} (hsg : IsStrongGiuga n) :
    ∀ p ∈ n.primeFactors, (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1) := by
  rcases hsg with ⟨hcomp, hdvd_n⟩
  have hn2 : 2 ≤ n := hcomp.1
  have hn0 : 0 < n := by omega
  have hnm1 : 0 < n - 1 := by omega
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd_sum : p ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1 : ℕ) :=
    dvd_trans hp_dvd hdvd_n
  have hz : ((1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1 : ℕ) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd_sum
  rw [Nat.cast_add, Nat.cast_one, sum_Ioo_eq_sum_range_pow hn0 hnm1] at hz
  have hrange : Finset.range n = Finset.range ((n / p) * p) := by
    rw [Nat.div_mul_cancel hp_dvd]
  rw [hrange, sum_range_pow_zmod_mul, sum_range_eq_sum_univ_zmod] at hz
  have hkorselt : (p - 1) ∣ (n - 1) := by
    by_contra hndvd
    rw [sum_pow_zmod_eq_zero_of_not_dvd hndvd, mul_zero, add_zero] at hz
    exact one_ne_zero hz
  have hgiuga : p ∣ (n / p - 1) := by
    rw [sum_pow_zmod_eq_neg_one_of_dvd hnm1 hkorselt, mul_neg_one] at hz
    have hq1 : ((n / p : ℕ) : ZMod p) = 1 := by
      have h1 : (1 : ZMod p) + -((n / p : ℕ) : ZMod p) = 0 := hz
      exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)).symm
    have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn0 hp_dvd) hp_prime.pos
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hge1, hq1, Nat.cast_one, sub_self]
  exact ⟨hkorselt, hgiuga⟩

lemma strongGiuga_squarefree {n : ℕ} (hsg : IsStrongGiuga n) : Squarefree n := by
  have hn0 : n ≠ 0 := by have := hsg.1.1; omega
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) hpp
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
  have hdvd1 : p ∣ n / p - 1 := (strongGiuga_korselt_and_giuga hsg p hmem).2
  rcases hpp with ⟨k, hk⟩
  have hdiv : n / p = p * k := by
    rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
  have hdvd2 : p ∣ n / p := ⟨k, hdiv⟩
  have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn) hp.pos
  have h1 : p ∣ 1 := by
    have hadd : n / p - 1 + 1 = n / p := Nat.sub_add_cancel hge1
    exact (Nat.dvd_add_right hdvd1).mp (hadd.symm ▸ hdvd2)
  exact hp.not_dvd_one h1

lemma strongGiuga_div_p_mul_pred {n : ℕ} (hsg : IsStrongGiuga n) :
    ∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1) := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn0 : 0 < n := by have := hsg.1.1; omega
  have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn0 hp_dvd) hp_prime.pos
  rcases strongGiuga_korselt_and_giuga hsg p hp with ⟨hkorselt, hgiuga⟩
  have hident : n - 1 = p * (n / p - 1) + (p - 1) := by
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
    have hp1 : 1 ≤ p := hp_prime.one_le
    zify [hp1, hge1, show 1 ≤ n by omega]
    have hmulZ : (p : ℤ) * ((n / p : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hmul
    linarith
  have hdvd_pmul : (p - 1) ∣ p * (n / p - 1) := by
    rw [hident] at hkorselt
    exact (Nat.dvd_add_left (dvd_refl (p - 1))).mp hkorselt
  have hcop : Nat.Coprime (p - 1) p := by
    have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_prime.one_le
    rw [← h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hpred : (p - 1) ∣ (n / p - 1) := hcop.dvd_of_dvd_mul_left hdvd_pmul
  exact hcop.symm.mul_dvd_of_dvd_of_dvd hgiuga hpred

lemma prod_primeFactors_of_squarefree {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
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

lemma dvd_of_squarefree_forall_primeFactors_dvd {n m : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n)
    (h : ∀ p ∈ n.primeFactors, p ∣ m) : n ∣ m := by
  rw [← prod_primeFactors_of_squarefree hn0 hsq]
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ m) → ∏ p ∈ s, p ∣ m := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have ha_p : a.Prime := (hs a (Finset.mem_insert_self a s)).1
      have ha_d : a ∣ m := (hs a (Finset.mem_insert_self a s)).2
      have hs_d : ∏ p ∈ s, p ∣ m := ih fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_p (hs p (Finset.mem_insert_of_mem hp)).1).mpr
          (fun hEq => ha (hEq ▸ hp))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d
  exact haux n.primeFactors fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, h p hp⟩

lemma two_le_primeFactors_card_of_composite_squarefree {n : ℕ} (hcomp : n.Composite)
    (hsq : Squarefree n) : 2 ≤ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by have := hcomp.1; omega
  have hprod := prod_primeFactors_of_squarefree hn0 hsq
  by_contra hlt
  have hle : n.primeFactors.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
    have := hcomp.1; omega
  · rcases Finset.card_eq_one.mp h1 with ⟨p, hp⟩
    have hmem : p ∈ n.primeFactors := by rw [hp]; simp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hmem
    rw [hp, Finset.prod_singleton] at hprod
    exact hcomp.2 (hprod ▸ hp_prime)

lemma strongGiuga_odd {n : ℕ} (hsg : IsStrongGiuga n) : Odd n := by
  have hsq := strongGiuga_squarefree hsg
  have hcard := two_le_primeFactors_card_of_composite_squarefree hsg.1 hsq
  have hne : (n.primeFactors.erase 2).Nonempty := by
    have hle : n.primeFactors.card - 1 ≤ (n.primeFactors.erase 2).card :=
      Finset.pred_card_le_card_erase
    exact Finset.card_pos.mp (by omega)
  rcases hne with ⟨q, hq⟩
  have hq_ne2 : q ≠ 2 := (Finset.mem_erase.mp hq).1
  have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : q % 2 = 1 := by
    rcases hq_prime.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hq_ne2
    · exact hodd
  have h2_dvd_q1 : 2 ∣ q - 1 := by omega
  have h2_dvd_n1 : 2 ∣ n - 1 := dvd_trans h2_dvd_q1 (strongGiuga_korselt_and_giuga hsg q hq_mem).1
  have hn2 : 2 ≤ n := hsg.1.1
  rcases h2_dvd_n1 with ⟨k, hk⟩
  exact ⟨k, by omega⟩

lemma strongGiuga_normal_set {n : ℕ} (hsg : IsStrongGiuga n) :
    ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1)) := by
  intro p hp q hq hdvd
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hn0 : 0 < n := by have := hsg.1.1; omega
  have hpq_ne : p ≠ q := by
    intro heq
    subst heq
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq_ne
  have hpq_dvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hp_dvd_div : p ∣ n / q := by
    rcases hpq_dvd with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm, mul_comm p q, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]
  have hp_dvd_sub : p ∣ n / q - 1 :=
    dvd_trans hdvd (dvd_trans (dvd_mul_left (q - 1) q) (strongGiuga_div_p_mul_pred hsg q hq))
  have hge1 : 1 ≤ n / q := Nat.div_pos (Nat.le_of_dvd hn0 hq_dvd) hq_prime.pos
  have hp_dvd_one : p ∣ 1 := by
    have hadd : n / q - 1 + 1 = n / q := Nat.sub_add_cancel hge1
    exact (Nat.dvd_add_right hp_dvd_sub).mp (hadd.symm ▸ hp_dvd_div)
  exact hp_prime.not_dvd_one hp_dvd_one

lemma strongGiuga_reciprocal_sum {n : ℕ} (hsg : IsStrongGiuga n) :
    ∃ k : ℕ, 1 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) := by
  have hn2 : 2 ≤ n := hsg.1.1
  have hn0 : n ≠ 0 := by omega
  have hsq := strongGiuga_squarefree hsg
  have hcard := two_le_primeFactors_card_of_composite_squarefree hsg.1 hsq
  set S : ℕ := ∑ p ∈ n.primeFactors, n / p
  have hS_ge2 : 2 ≤ S := by
    have h1 : ∀ p ∈ n.primeFactors, 1 ≤ n / p := fun p hp =>
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos
    have hsum_ge : n.primeFactors.card ≤ S := by
      simpa using Finset.sum_le_sum h1
    omega
  have hn_dvd : n ∣ S - 1 := by
    refine dvd_of_squarefree_forall_primeFactors_dvd hn0 hsq fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hsplit : S = n / p + ∑ q ∈ n.primeFactors.erase p, n / q :=
      (Finset.add_sum_erase _ _ hp).symm
    have hge1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
    have hsub_eq : S - 1 = (n / p - 1) + ∑ q ∈ n.primeFactors.erase p, n / q := by omega
    rw [hsub_eq]
    refine dvd_add (strongGiuga_korselt_and_giuga hsg p hp).2 ?_
    refine Finset.dvd_sum fun q hq => ?_
    have hq_ne : q ≠ p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr (Ne.symm hq_ne)
    rcases hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm, mul_comm p q, mul_assoc, Nat.mul_div_cancel_left _ hq_prime.pos]
  rcases hn_dvd with ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, mul_zero] at hk
    omega
  refine ⟨k, hk1, ?_⟩
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hS_eq : (S : ℚ) - 1 = (n : ℚ) * (k : ℚ) := by
    have hnat : S = n * k + 1 := by omega
    have hq : (S : ℚ) = (n : ℚ) * (k : ℚ) + 1 := by exact_mod_cast hnat
    linarith
  have hsumQ : ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) = (S : ℚ) / (n : ℚ) := by
    dsimp [S]
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
    have hmul : ((n / p : ℕ) : ℚ) * (p : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hp_dvd
    field_simp
    linarith
  rw [hsumQ, ← sub_div, hS_eq, mul_div_cancel_left₀ _ hnQ]

lemma four_le_primeFactors_card {n k : ℕ} (hodd : Odd n) (hn0 : 0 < n) (hk : 1 ≤ k)
    (heq : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) :
    4 ≤ n.primeFactors.card := by
  have hgt : (1 : ℚ) < ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) := by
    have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hnQ : (0 : ℚ) < 1 / (n : ℚ) := by positivity
    linarith
  have hle : ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) ≤ (n.primeFactors.card : ℚ) * (1 / 3 : ℚ) := by
    have hterm : ∀ r ∈ n.primeFactors, (1 / (r : ℚ)) ≤ (1 / 3 : ℚ) := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrodd : Odd r := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hr)
      have hr3 : 3 ≤ r := by
        rcases hrodd with ⟨t, ht⟩
        have := hrp.two_le; omega
      have hr3Q : (3 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr3
      exact one_div_le_one_div_of_le (by norm_num) hr3Q
    calc ∑ r ∈ n.primeFactors, (1 / (r : ℚ))
        ≤ ∑ _r ∈ n.primeFactors, (1 / 3 : ℚ) := Finset.sum_le_sum hterm
      _ = (n.primeFactors.card : ℚ) * (1 / 3 : ℚ) := by simp
  have hcardQ : (3 : ℚ) < (n.primeFactors.card : ℚ) := by linarith
  have hcard3 : 3 < n.primeFactors.card := by exact_mod_cast hcardQ
  omega

/- ### Section 3: Totient and LCM helpers -/

lemma totient_eq_prod_of_squarefree {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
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
  conv_lhs => rw [← prod_primeFactors_of_squarefree hn0 hsq]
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

/- ### Section 4: Assembly into `main` -/

theorem main : H1 → H2 → H3 → H4 → type_of% @AgohGiuga.agoh_giuga.variants.giuga := by
  intro h1 h2 h3 h4 n hn2
  constructor
  · exact prime_dvd_sum_pow n
  · intro hdvd
    by_contra hnp
    have hcomp : n.Composite := ⟨hn2, hnp⟩
    have hsg : IsStrongGiuga n := ⟨hcomp, hdvd⟩
    have hsqf := strongGiuga_squarefree hsg
    have hodd := strongGiuga_odd hsg
    have hdiv := strongGiuga_div_p_mul_pred hsg
    have hnorm := strongGiuga_normal_set hsg
    obtain ⟨k, hk1, hsumk⟩ := strongGiuga_reciprocal_sum hsg
    have hn0 : 0 < n := by omega
    have hcard4 : 4 ≤ n.primeFactors.card := four_le_primeFactors_card hodd hn0 hk1 hsumk
    have hp2_sub : ∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p := by
      intro p hp
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hsub : n - p = p * (n / p - 1) := by
        have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
        rw [Nat.mul_sub_left_distrib, hmul, mul_one]
      rw [hsub, sq, mul_assoc]
      exact Nat.mul_dvd_mul_left p (hdiv p hp)
    have htot_eq : n.totient = ∏ p ∈ n.primeFactors, (p - 1) :=
      totient_eq_prod_of_squarefree hn0.ne' hsqf
    have hcop_ntot : Nat.Coprime n n.totient := by
      rw [htot_eq]
      refine Nat.coprime_of_dvd fun r hr hrn hrtot => ?_
      have hrm : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn0.ne'⟩
      obtain ⟨q, hqm, hrq⟩ := (hr.prime.dvd_finsetProd_iff _).mp hrtot
      exact hnorm r hrm q hqm hrq
    have h2pow_tot : 2 ^ n.primeFactors.card ∣ n.totient := by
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
        rcases hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp) with ⟨t, ht⟩
        exact ⟨t, by omega⟩
    let Λ := n.primeFactors.lcm (fun p => p - 1)
    have hΛ_dvd : Λ ∣ n - 1 := Finset.lcm_dvd fun p hp => (strongGiuga_korselt_and_giuga hsg p hp).1
    have hΛ_tot : Λ ∣ n.totient := by
      rw [htot_eq]
      exact Finset.lcm_dvd fun p hp => Finset.dvd_prod_of_mem (fun q => q - 1) hp
    have h2Λ : 2 ∣ Λ := by
      have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp⟩ := hne
      have hpo : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      have h2p : 2 ∣ p - 1 := by rcases hpo with ⟨t, ht⟩; exact ⟨t, by omega⟩
      exact dvd_trans h2p (Finset.dvd_lcm hp)
    have hcop_nΛ : Nat.Coprime n Λ := by
      refine Nat.coprime_of_dvd fun r hr hrn hrΛ => ?_
      exact hr.not_dvd_one (hcop_ntot.gcd_eq_one ▸ Nat.dvd_gcd hrn (dvd_trans hrΛ hΛ_tot))
    by_cases h7n : 7 ∣ n
    · have h7_mem : 7 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by decide, h7n, hn0.ne'⟩
      have h42 : 42 ∣ n / 7 - 1 := hdiv 7 h7_mem
      have hn294 : n % 294 = 7 := by
        rcases h42 with ⟨t, ht⟩
        have hdiv7 : 7 * (n / 7) = n := Nat.mul_div_cancel' h7n
        have hge1 : 1 ≤ n / 7 := Nat.div_pos (Nat.le_of_dvd hn0 h7n) (by decide)
        omega
      have hnot7tot : ¬ (7 ∣ n.totient) := fun h7tot =>
        (by decide : Nat.Prime 7).not_dvd_one (hcop_ntot.gcd_eq_one ▸ Nat.dvd_gcd h7n h7tot)
      have hno1 : ∀ p ∈ n.primeFactors, p % 7 ≠ 1 := by
        intro p hp hmod
        exact hnorm 7 h7_mem p hp ⟨(p - 1) / 7, by omega⟩
      exact h1 n hcomp hsqf hodd hcard4 hdiv hp2_sub hnorm hcop_ntot h2pow_tot
        ⟨k, Λ, hk1, hsumk, rfl, hΛ_dvd, hΛ_tot, h2Λ, hcop_nΛ, h7n, hn294, hnot7tot, hno1⟩
    · by_cases h7Λ : 7 ∣ Λ
      · have h7tot : 7 ∣ n.totient := dvd_trans h7Λ hΛ_tot
        have h14Λ : 14 ∣ Λ :=
          (by decide : Nat.Coprime 2 7).mul_dvd_of_dvd_of_dvd h2Λ h7Λ
        have hn14 : n % 14 = 1 := by
          rcases dvd_trans h14Λ hΛ_dvd with ⟨t, ht⟩
          omega
        have hex14 : ∃ p ∈ n.primeFactors, p % 14 = 1 := by
          obtain ⟨p, hp, h7p⟩ := prime_dvd_finset_lcm (by decide : Nat.Prime 7) h7Λ
          have hpo : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
          rcases hpo with ⟨a, ha⟩
          rcases h7p with ⟨b, hb⟩
          exact ⟨p, hp, by omega⟩
        exact h2 n hcomp hsqf hodd hcard4 hdiv hp2_sub hnorm hcop_ntot h2pow_tot
          ⟨k, Λ, hk1, hsumk, rfl, hΛ_dvd, hΛ_tot, h2Λ, hcop_nΛ, h7Λ, h7tot, h7n, hn14, hex14⟩
      · have hnot7tot : ¬ (7 ∣ n.totient) := by
          rw [htot_eq]
          intro h7tot
          obtain ⟨q, hqm, h7q⟩ := ((by decide : Nat.Prime 7).prime.dvd_finsetProd_iff _).mp h7tot
          exact h7Λ (dvd_trans h7q (Finset.dvd_lcm hqm))
        have hno7 : ∀ p ∈ n.primeFactors, p % 7 ≠ 0 ∧ p % 7 ≠ 1 := by
          intro p hp
          refine ⟨fun h0 => h7n (dvd_trans ⟨p / 7, by omega⟩ (Nat.dvd_of_mem_primeFactors hp)),
                  fun h1 => h7Λ (dvd_trans ⟨(p - 1) / 7, by omega⟩ (Finset.dvd_lcm hp))⟩
        by_cases h3n : 3 ∣ n
        · have h3_mem : 3 ∈ n.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0.ne'⟩
          have h6 : 6 ∣ n / 3 - 1 := hdiv 3 h3_mem
          have hn18 : n % 18 = 3 := by
            rcases h6 with ⟨t, ht⟩
            have hdiv3 : 3 * (n / 3) = n := Nat.mul_div_cancel' h3n
            have hge1 : 1 ≤ n / 3 := Nat.div_pos (Nat.le_of_dvd hn0 h3n) (by decide)
            omega
          have hnot3tot : ¬ (3 ∣ n.totient) := fun h3tot =>
            Nat.prime_three.not_dvd_one (hcop_ntot.gcd_eq_one ▸ Nat.dvd_gcd h3n h3tot)
          have hmod3 : ∀ p ∈ n.primeFactors, p = 3 ∨ p % 3 = 2 := by
            intro p hp
            have hp_pr := Nat.prime_of_mem_primeFactors hp
            by_cases hp3 : p = 3
            · exact Or.inl hp3
            · right
              have hnot3p : ¬ (3 ∣ p) := fun h3p =>
                hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_pr).mp h3p).symm
              have hnot3p1 : ¬ (3 ∣ p - 1) := hnorm 3 h3_mem p hp
              omega
          exact h3 n hcomp hsqf hodd hcard4 hdiv hp2_sub hnorm hcop_ntot h2pow_tot
            ⟨k, Λ, hk1, hsumk, rfl, hΛ_dvd, hΛ_tot, h2Λ, hcop_nΛ, h7n, h7Λ, hnot7tot,
              hno7, h3n, hn18, hnot3tot, hmod3⟩
        · have hall : ∀ p ∈ n.primeFactors, 5 ≤ p ∧ p % 7 ≠ 0 ∧ p % 7 ≠ 1 := by
            intro p hp
            have hp_pr := Nat.prime_of_mem_primeFactors hp
            have hpo : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
            have hp_ne3 : p ≠ 3 := fun heq => h3n (heq ▸ Nat.dvd_of_mem_primeFactors hp)
            have hp5 : 5 ≤ p := by
              rcases hpo with ⟨t, ht⟩
              have := hp_pr.two_le; omega
            exact ⟨hp5, (hno7 p hp).1, (hno7 p hp).2⟩
          exact h4 n hcomp hsqf hodd hcard4 hdiv hp2_sub hnorm hcop_ntot h2pow_tot
            ⟨k, Λ, hk1, hsumk, rfl, hΛ_dvd, hΛ_tot, h2Λ, hcop_nΛ, h7n, h7Λ, hnot7tot, h3n, hall⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R6
