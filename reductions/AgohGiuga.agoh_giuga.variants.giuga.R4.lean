import FormalConjectures.Wikipedia.AgohGiuga

/-!
# Two-largest-primes hyperbolic cofactor and CRT reduction of the Agoh-Giuga conjecture

Reduction `AgohGiuga.agoh_giuga.variants.giuga.R4`.

For any counterexample `n` to the Agoh-Giuga conjecture (an odd squarefree composite
number satisfying `r * (r - 1) ∣ n / r - 1` and the normal-set condition `r ∤ s - 1`
for all prime factors `r, s ∣ n`, with `∑_{r ∣ n} 1 / r - 1 / n = k ≥ 1`), we prove
unconditionally that `4 ≤ n.primeFactors.card` and extract the two largest prime factors
`p < q` of `n`, together with the squarefree cofactor `m = n / (p * q)`, reciprocal-sum
numerator `D = ∑_{r ∣ m} m / r`, residue defect `A = m - D % m`, and half-exponent
LCM `L = lcm_{r ∣ m} (r - 1) / 2`.

We establish unconditionally:
1. Hyperbolic balance: `A * (p * q) + 1 = m * (p + q)`, `D + A = k * m`,
   `(A * p - m) * (A * q - m) = m ^ 2 - A`, `m < A * p < 2 * m < A * q`,
   `q - 1 ∣ A * p - m`, and `p - 1 ∣ A * q - m`.
2. Coprimality and divisor-count bounds: `Nat.Coprime A m`, `Nat.Coprime m (2 * L)`,
   `2 * L ∣ n - 1`, `n.primeFactors.card - 2 ≤ L.divisors.card`, and
   `∀ r ∈ m.primeFactors, r ≤ 2 * L + 1`.
3. A 4-way structural split along `(p * q < 2 * m * L vs 2 * m * L ≤ p * q)` and
   `(Odd L vs 2 ∣ L)`:
   - In the small-pair regime `p * q < 2 * m * L`, the pair `(p, q)` is uniquely
     determined by `(m, A, L)` via CRT.
   - In the large-pair regime `2 * m * L ≤ p * q`, we obtain `A * L < q` and
     `2 * m * L < q ^ 2`.
   - `Odd L` forces every prime factor `r ∣ m` to satisfy `r % 4 = 3`;
     `2 ∣ L` forces `4 ∣ n - 1` and some prime factor `r ∣ m` with `r % 4 = 1`.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4

open AgohGiuga
open scoped Nat

def H1 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1)) →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1))) →
    (∃ k p q m D A L : ℕ,
      1 ≤ k ∧ ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      Odd L ∧ (∀ r ∈ m.primeFactors, r % 4 = 3) ∧
      p * q < 2 * m * L ∧
      (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
        2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

def H2 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1)) →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1))) →
    (∃ k p q m D A L : ℕ,
      1 ≤ k ∧ ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      2 ∣ L ∧ 4 ∣ n - 1 ∧ (∃ r ∈ m.primeFactors, r % 4 = 1) ∧
      p * q < 2 * m * L ∧
      (∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
        2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q)) →
    False

def H3 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1)) →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1))) →
    (∃ k p q m D A L : ℕ,
      1 ≤ k ∧ ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      Odd L ∧ (∀ r ∈ m.primeFactors, r % 4 = 3) ∧
      2 * m * L ≤ p * q ∧ A * L < q ∧ 2 * m * L < q ^ 2) →
    False

def H4 : Prop :=
  ∀ n : ℕ, n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ r ∈ n.primeFactors, r * (r - 1) ∣ (n / r - 1)) →
    (∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, ¬ (r ∣ (s - 1))) →
    (∃ k p q m D A L : ℕ,
      1 ≤ k ∧ ∑ r ∈ n.primeFactors, (1 / (r : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ p < q ∧
      (∀ r ∈ n.primeFactors, r ≤ q ∧ (r ≠ q → r ≤ p)) ∧
      m = n / (p * q) ∧ D = ∑ r ∈ m.primeFactors, m / r ∧ A = m - D % m ∧
      L = m.primeFactors.lcm (fun r => (r - 1) / 2) ∧
      A * (p * q) + 1 = m * (p + q) ∧ D + A = k * m ∧
      Nat.Coprime A m ∧ Nat.Coprime m (2 * L) ∧
      m < A * p ∧ A * p < 2 * m ∧ 2 * m < A * q ∧
      (A * p - m) * (A * q - m) = m ^ 2 - A ∧
      q - 1 ∣ A * p - m ∧ p - 1 ∣ A * q - m ∧
      2 * L ∣ n - 1 ∧ n.primeFactors.card - 2 ≤ L.divisors.card ∧
      (∀ r ∈ m.primeFactors, r ≤ 2 * L + 1) ∧
      2 ∣ L ∧ 4 ∣ n - 1 ∧ (∃ r ∈ m.primeFactors, r % 4 = 1) ∧
      2 * m * L ≤ p * q ∧ A * L < q ∧ 2 * m * L < q ^ 2) →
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
    ∃ k : ℕ, 1 ≤ k ∧ ∑ p ∈ n.primeFactors, (n / p) = k * n + 1 ∧
      ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) := by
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
  have hS_nat : S = k * n + 1 := by
    have hmul : n * k = k * n := mul_comm n k
    omega
  refine ⟨k, hk1, hS_nat, ?_⟩
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hS_eq : (S : ℚ) - 1 = (n : ℚ) * (k : ℚ) := by
    have hq : (S : ℚ) = (k : ℚ) * (n : ℚ) + 1 := by exact_mod_cast hS_nat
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

/- ### Section 3: Two-largest-primes cofactor, LCM, and CRT uniqueness -/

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
    obtain ⟨k, hk1, hS_nat, hsumk⟩ := strongGiuga_reciprocal_sum hsg
    have hn0 : 0 < n := by omega
    have hcard4 : 4 ≤ n.primeFactors.card := four_le_primeFactors_card hodd hn0 hk1 hsumk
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
    have hp_odd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have hq_odd : Odd q := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have hp3 : 3 ≤ p := by rcases hp_odd with ⟨t, ht⟩; have := hp_pr.two_le; omega
    have hq5 : 5 ≤ q := by rcases hq_odd with ⟨t, ht⟩; omega
    let m := n / (p * q)
    let D := ∑ r ∈ m.primeFactors, m / r
    let A := m - D % m
    let L := m.primeFactors.lcm (fun r => (r - 1) / 2)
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
    have hm_odd : Odd m := (Nat.odd_mul.mp (hm_mul.symm ▸ hodd)).1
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
      have hq_div : q - 1 ∣ n / q - 1 := dvd_trans (dvd_mul_left (q - 1) q) (hdiv q hq)
      have hnq : n / q = m * p := by rw [← hm_mul, ← mul_assoc, Nat.mul_div_cancel _ hq_pr.pos]
      rw [hnq] at hq_div
      have heq_mp : (A * p - m) * q = m * p - 1 := by
        have hmp1 : 1 ≤ m * p := Nat.mul_pos hm_pos hp_pr.pos
        zify [hmAp.le, hmp1]
        have hbZ : (A : ℤ) * ((p : ℤ) * (q : ℤ)) + 1 = (m : ℤ) * ((p : ℤ) + (q : ℤ)) := by exact_mod_cast hbal
        nlinarith only [hbZ]
      rw [← heq_mp] at hq_div
      have hcop_q : Nat.Coprime (q - 1) q := by
        have h1 : q - 1 + 1 = q := Nat.sub_add_cancel hq_pr.one_le
        rw [← h1]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      exact hcop_q.dvd_of_dvd_mul_right hq_div
    have hp1_dvd : p - 1 ∣ A * q - m := by
      have hp_div : p - 1 ∣ n / p - 1 := dvd_trans (dvd_mul_left (p - 1) p) (hdiv p hp)
      have hnp' : n / p = m * q := by
        rw [← hm_mul, mul_comm p q, ← mul_assoc, Nat.mul_div_cancel _ hp_pr.pos]
      rw [hnp'] at hp_div
      have heq_mq : (A * q - m) * p = m * q - 1 := by
        have hmq1 : 1 ≤ m * q := Nat.mul_pos hm_pos hq_pr.pos
        have hmAq : m ≤ A * q := by omega
        zify [hmAq, hmq1]
        have hbZ : (A : ℤ) * ((p : ℤ) * (q : ℤ)) + 1 = (m : ℤ) * ((p : ℤ) + (q : ℤ)) := by exact_mod_cast hbal
        nlinarith only [hbZ]
      rw [← heq_mq] at hp_div
      have hcop_p : Nat.Coprime (p - 1) p := by
        have h1 : p - 1 + 1 = p := Nat.sub_add_cancel hp_pr.one_le
        rw [← h1]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      exact hcop_p.dvd_of_dvd_mul_right hp_div
    have hL0 : L ≠ 0 := by
      intro h0
      have hne_m : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      have hzero : ∃ r ∈ m.primeFactors, (r - 1) / 2 = 0 := by
        by_contra hall; push Not at hall
        have hpos : 0 < L := by
          have : ∀ s : Finset ℕ, (∀ r ∈ s, (r - 1) / 2 ≠ 0) → 0 < s.lcm (fun r => (r - 1) / 2) := by
            intro s
            induction s using Finset.induction with
            | empty => intro _; simp
            | @insert a t ha ih =>
              intro hs
              rw [Finset.lcm_insert]
              have ha0 : 0 < (a - 1) / 2 := Nat.pos_of_ne_zero (hs a (Finset.mem_insert_self a t))
              have ht0 : 0 < t.lcm (fun r => (r - 1) / 2) := ih fun r hr => hs r (Finset.mem_insert_of_mem hr)
              exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha0.ne' ht0.ne')
          exact this m.primeFactors hall
        omega
      obtain ⟨r, hrm, hr0⟩ := hzero
      have hrp := Nat.prime_of_mem_primeFactors hrm
      have hrodd : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
      rcases hrodd with ⟨t, ht⟩; have := hrp.two_le; omega
    have hL2 : 2 * L ∣ n - 1 := by
      have hhalf : L ∣ (n - 1) / 2 := by
        refine Finset.lcm_dvd fun r hrm => ?_
        have hr_korselt : r - 1 ∣ n - 1 := (strongGiuga_korselt_and_giuga hsg r (hm_sub hrm)).1
        have hrodd : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
        rcases hrodd with ⟨a, ha⟩
        rcases hodd with ⟨b, hb⟩
        have h1 : 2 * a ∣ 2 * b := by
          have hr1 : r - 1 = 2 * a := by omega
          have hn1 : n - 1 = 2 * b := by omega
          rwa [hr1, hn1] at hr_korselt
        have h2 : a ∣ b := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h1
        have ha_eq : (r - 1) / 2 = a := by omega
        have hb_eq : (n - 1) / 2 = b := by omega
        rwa [ha_eq, hb_eq]
      rcases hodd with ⟨b, hb⟩
      have hb_eq : (n - 1) / 2 = b := by omega
      rw [hb_eq] at hhalf
      have hmul2 : 2 * L ∣ 2 * b := Nat.mul_dvd_mul_left 2 hhalf
      have hn1 : n - 1 = 2 * b := by omega
      rwa [hn1]
    have hcop_m2L : Nat.Coprime m (2 * L) := by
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
    have hPdiv : n.primeFactors.card - 2 ≤ L.divisors.card := by rwa [← hm_card]
    have hm1 : 1 ≤ m * (p * q) := by rw [hm_mul]; exact hn0
    by_cases hlt : p * q < 2 * m * L
    · have hcrt : ∀ p' q' : ℕ, p' < q' → A * (p' * q') + 1 = m * (p' + q') →
          2 * L ∣ m * (p' * q') - 1 → p' * q' < 2 * m * L → p' = p ∧ q' = q := by
        intro p' q' hpq' hbal' hL' hlt'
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
      by_cases h2L : 2 ∣ L
      · have h4n : 4 ∣ n - 1 := by
          rcases h2L with ⟨t, ht⟩
          exact dvd_trans ⟨t, by linarith⟩ hL2
        have hex1 : ∃ r ∈ m.primeFactors, r % 4 = 1 := by
          obtain ⟨r, hrm, hr2⟩ := prime_dvd_finset_lcm Nat.prime_two h2L
          have hrodd : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
          rcases hrodd with ⟨t, ht⟩
          rcases hr2 with ⟨u, hu⟩
          exact ⟨r, hrm, by omega⟩
        exact h2 n hcomp hsqf hodd hcard4 hdiv hnorm ⟨k, p, q, m, D, A, L, hk1, hsumk, hp, hq, hpq, hmax,
          rfl, rfl, rfl, rfl, hbal, hDA, hcop_Am, hcop_m2L, hmAp, hAp2m, h2mAq, hprod_eq,
          hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le, h2L, h4n, hex1, hlt, hcrt⟩
      · have hLodd : Odd L := Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => h2L ⟨t, by omega⟩
        have hall3 : ∀ r ∈ m.primeFactors, r % 4 = 3 := by
          intro r hrm
          have hrodd : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
          have hdvd : (r - 1) / 2 ∣ L := Finset.dvd_lcm hrm
          have hnot2 : ¬ (2 ∣ (r - 1) / 2) := fun h2 => h2L (dvd_trans h2 hdvd)
          rcases hrodd with ⟨t, ht⟩; omega
        exact h1 n hcomp hsqf hodd hcard4 hdiv hnorm ⟨k, p, q, m, D, A, L, hk1, hsumk, hp, hq, hpq, hmax,
          rfl, rfl, rfl, rfl, hbal, hDA, hcop_Am, hcop_m2L, hmAp, hAp2m, h2mAq, hprod_eq,
          hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le, hLodd, hall3, hlt, hcrt⟩
    · have hge : 2 * m * L ≤ p * q := Nat.le_of_not_lt hlt
      have hALq : A * L < q := by
        have h1 : A * p * L < 2 * m * L := Nat.mul_lt_mul_of_pos_right hAp2m (Nat.pos_of_ne_zero hL0)
        have h2 : p * (A * L) < p * q := by nlinarith only [h1, hge]
        exact (Nat.mul_lt_mul_left hp_pr.pos).mp h2
      have h2mLq2 : 2 * m * L < q ^ 2 := by
        have h1 : p * q < q * q := Nat.mul_lt_mul_of_pos_right hpq hq_pr.pos
        nlinarith only [hge, h1]
      by_cases h2L : 2 ∣ L
      · have h4n : 4 ∣ n - 1 := by
          rcases h2L with ⟨t, ht⟩
          exact dvd_trans ⟨t, by linarith⟩ hL2
        have hex1 : ∃ r ∈ m.primeFactors, r % 4 = 1 := by
          obtain ⟨r, hrm, hr2⟩ := prime_dvd_finset_lcm Nat.prime_two h2L
          have hrodd : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
          rcases hrodd with ⟨t, ht⟩
          rcases hr2 with ⟨u, hu⟩
          exact ⟨r, hrm, by omega⟩
        exact h4 n hcomp hsqf hodd hcard4 hdiv hnorm ⟨k, p, q, m, D, A, L, hk1, hsumk, hp, hq, hpq, hmax,
          rfl, rfl, rfl, rfl, hbal, hDA, hcop_Am, hcop_m2L, hmAp, hAp2m, h2mAq, hprod_eq,
          hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le, h2L, h4n, hex1, hge, hALq, h2mLq2⟩
      · have hLodd : Odd L := Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => h2L ⟨t, by omega⟩
        have hall3 : ∀ r ∈ m.primeFactors, r % 4 = 3 := by
          intro r hrm
          have hrodd : Odd r := hm_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hrm)
          have hdvd : (r - 1) / 2 ∣ L := Finset.dvd_lcm hrm
          have hnot2 : ¬ (2 ∣ (r - 1) / 2) := fun h2 => h2L (dvd_trans h2 hdvd)
          rcases hrodd with ⟨t, ht⟩; omega
        exact h3 n hcomp hsqf hodd hcard4 hdiv hnorm ⟨k, p, q, m, D, A, L, hk1, hsumk, hp, hq, hpq, hmax,
          rfl, rfl, rfl, rfl, hbal, hDA, hcop_Am, hcop_m2L, hmAp, hAp2m, h2mAq, hprod_eq,
          hq1_dvd, hp1_dvd, hL2, hPdiv, hr_le, hLodd, hall3, hge, hALq, h2mLq2⟩

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R4
