import FormalConjectures.ErdosProblems.«416»
import Mathlib.NumberTheory.SumPrimeReciprocals

open Filter Finset
open scoped BigOperators Topology

namespace OMA.E416

private lemma totR (n : ℕ) : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n); push_cast at h; exact h

private lemma smallTot (E : Finset ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ q : ℕ, 0 < q ∧ (∀ p ∈ q.primeFactors, p ∉ E) ∧ (q.totient : ℝ) < c * q := by
  classical
  let rem (p : ℕ) : ℝ := if p.Prime ∧ p ∉ E then (p : ℝ)⁻¹ else 0
  have hnot : ¬ Summable rem := fun h => not_summable_one_div_on_primes <| by
    have hd : Summable fun p : ℕ => if p ∈ E ∧ p.Prime then (p : ℝ)⁻¹ else 0 :=
      summable_of_ne_finset_zero (s := E) fun p hp => by simp [hp]
    convert h.add hd using 1; funext p
    by_cases hpr : p.Prime <;> by_cases hp : p ∈ E <;> simp [rem, Set.indicator, hpr, hp, one_div]
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, -Real.log c < ∑ p ∈ s, rem p := by
    by_contra! h; exact hnot (summable_of_sum_le (fun p => by dsimp [rem]; split <;> positivity) h)
  let P := s.filter fun p => p.Prime ∧ p ∉ E
  have hpr : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2.1
  have hsum : -Real.log c < ∑ p ∈ P, (p : ℝ)⁻¹ := by simpa only [P, sum_filter, rem] using hs
  let q := ∏ p ∈ P, p
  have hq : 0 < q := prod_pos fun p hp => (hpr p hp).pos
  have hqf : q.primeFactors = P := Nat.primeFactors_prod hpr
  refine ⟨q, hq, hqf ▸ fun p hp => (mem_filter.mp hp).2.2, ?_⟩
  have bnd : ∏ p ∈ P, (1 - (p : ℝ)⁻¹) < c := calc
    _ ≤ ∏ p ∈ P, Real.exp (-(p : ℝ)⁻¹) := prod_le_prod
      (fun p hp => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hpr p hp).one_lt.le)))
      fun p _ => by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)
    _ = Real.exp (-∑ p ∈ P, (p : ℝ)⁻¹) := by rw [← Real.exp_sum, sum_neg_distrib]
    _ < c := Real.exp_log hc ▸ Real.exp_lt_exp.mpr (by linarith)
  rw [totR, hqf, mul_comm c]; exact mul_lt_mul_of_pos_left bnd (by exact_mod_cast hq)

private abbrev cop (q x : ℕ) := (Icc 1 x).filter fun n => q.Coprime n
private abbrev few (k : ℕ) (E : Finset ℕ) (x : ℕ) := (Icc 1 x).filter fun n => (n.primeFactors \ E).card ≤ k

private lemma evCop {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 0 < c) (ht : (q.totient : ℝ) ≤ c / 2 * q) :
    ∀ᶠ x : ℕ in atTop, ((cop q x).card : ℝ) ≤ c * x := by
  filter_upwards [eventually_ge_atTop q] with x hx
  have hc1 : (cop q x).card ≤ (x / q + 1) * q.totient := by
    rw [Nat.totient_eq_card_coprime q, ← card_range (x / q + 1), ← card_product]
    refine card_le_card_of_injOn (fun n => (n / q, n % q)) (fun n hn => ?_) fun a _ b _ e => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.mp (show n ∈ cop q x from hn)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp h1).2)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), by
          change q.gcd (n % q) = 1; rw [Nat.gcd_comm, ← Nat.gcd_rec]; exact h2⟩⟩
    · simpa only [Nat.mod_add_div] using congrArg₂ (fun d r => r + q * d) (congrArg Prod.fst e) (congrArg Prod.snd e)
  have hb : (x / q + 1) * q ≤ 2 * x := by
    rw [add_mul, one_mul, two_mul]; exact Nat.add_le_add (Nat.div_mul_le_self x q) hx
  calc ((cop q x).card : ℝ) ≤ ((x / q + 1 : ℕ) : ℝ) * q.totient := by exact_mod_cast hc1
    _ ≤ ((x / q + 1 : ℕ) : ℝ) * (c / 2 * q) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = c / 2 * (((x / q + 1 : ℕ) : ℝ) * q) := by ring
    _ ≤ c / 2 * (2 * x) := mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity)
    _ = c * x := by ring

private lemma evFew (k : ℕ) (E : Finset ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℕ in atTop, ((few k E x).card : ℝ) ≤ c * x := by
  induction k generalizing E c with
  | zero =>
    obtain ⟨q, hq, hd, ht⟩ := smallTot E (half_pos hc)
    filter_upwards [evCop hq hc ht.le] with x hx
    refine le_trans (Nat.cast_le.mpr (card_le_card fun n hn => ?_)) hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨h1, by_contra fun hnc => ?_⟩
    obtain ⟨p, hp, hpq, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have := card_pos.mpr ⟨p, mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := (mem_Icc.mp h1).1; omega⟩,
      hd p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩)⟩⟩
    omega
  | succ k ih =>
    obtain ⟨q, hq, hd, ht⟩ := smallTot E (half_pos (half_pos hc))
    filter_upwards [evCop hq (half_pos hc) ht.le, ih (E ∪ q.primeFactors) (half_pos hc)] with x hcop hfew
    have hsub : few (k + 1) E x ⊆ cop q x ∪ few k (E ∪ q.primeFactors) x := fun n hn => by
      obtain ⟨h1, h2⟩ := mem_filter.mp hn
      by_cases h : q.Coprime n
      · exact mem_union_left _ (mem_filter.mpr ⟨h1, h⟩)
      · obtain ⟨p, hp, hpq, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        have hpq' := Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩
        have hpn' := Nat.mem_primeFactors.mpr ⟨hp, hpn, by have := (mem_Icc.mp h1).1; omega⟩
        have hlt : (n.primeFactors \ (E ∪ q.primeFactors)).card < (n.primeFactors \ E).card :=
          card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
            ⟨fun a ha => let ⟨ha1, ha2⟩ := mem_sdiff.mp ha; mem_sdiff.mpr ⟨ha1, fun h => ha2 (mem_union_left _ h)⟩,
             fun heq => (mem_sdiff.mp (heq.symm ▸ mem_sdiff.mpr ⟨hpn', hd p hpq'⟩)).2 (mem_union_right _ hpq')⟩
        exact mem_union_right _ (mem_filter.mpr ⟨h1, by omega⟩)
    calc ((few (k + 1) E x).card : ℝ)
        ≤ (cop q x).card + (few k (E ∪ q.primeFactors) x).card := by
          exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
      _ ≤ c / 2 * x + c / 2 * x := add_le_add hcop hfew
      _ = c * x := by ring

open scoped Classical in
private lemma countTot (x k : ℕ) :
    ((Icc 1 x).filter fun n => ∃ m : ℕ, m.totient = n).card ≤ x / 2 ^ k + (few k ∅ (2 ^ k * x)).card := by
  classical
  have h2pow {n : ℕ} (hn : k < n.primeFactors.card) : 2 ^ k ∣ n.totient := by
    let O := n.primeFactors.erase 2
    have hk : k ≤ O.card := by
      by_cases h : 2 ∈ n.primeFactors
      · rw [show O.card = n.primeFactors.card - 1 from card_erase_of_mem h]; omega
      · simpa [O, erase_eq_of_notMem h] using hn.le
    refine (Nat.pow_dvd_pow 2 hk).trans ((?_ : 2 ^ O.card ∣ ∏ p ∈ O, (p - 1)).trans ?_)
    · rw [← prod_const]; exact prod_dvd_prod_of_dvd _ _ fun p hp =>
        ((Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2).even_sub_one (mem_erase.mp hp).1).two_dvd
    · rw [Nat.totient_eq_div_primeFactors_mul]
      exact (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _)).trans (Nat.dvd_mul_left _ _)
  have hle {n : ℕ} (hk : n.primeFactors.card ≤ k) : n ≤ 2 ^ k * n.totient := by
    have hprod : (1 / 2 : ℝ) ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
      rw [← prod_const]; refine prod_le_prod (fun _ _ => by norm_num) fun p hp => ?_
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le : (2 : ℝ) ≤ p)
      linarith
    have h : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ n.totient := by
      rw [totR]; exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans hprod) (by positivity)
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ (2 : ℝ) ^ k by positivity)
    rw [mul_left_comm ((2 : ℝ) ^ k), ← mul_pow] at hm; norm_num at hm; exact_mod_cast hm
  have hmult : ((Icc 1 x).filter fun n => 2 ^ k ∣ n).card ≤ x / 2 ^ k := by
    rw [← show (Icc 1 (x / 2 ^ k)).card = x / 2 ^ k by simp [Nat.card_Icc]]
    refine card_le_card_of_injOn (· / 2 ^ k) (fun n hn => ?_) fun a ha b hb h => ?_
    · obtain ⟨h1, h2⟩ := mem_filter.mp (show n ∈ (Icc 1 x).filter (2 ^ k ∣ ·) from hn)
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp h1).1 h2) (by positivity), Nat.div_le_div_right (mem_Icc.mp h1).2⟩
    · have ha' : 2 ^ k ∣ a := (mem_filter.mp (show a ∈ (Icc 1 x).filter (fun j => 2 ^ k ∣ j) from ha)).2
      have hb' : 2 ^ k ∣ b := (mem_filter.mp (show b ∈ (Icc 1 x).filter (fun j => 2 ^ k ∣ j) from hb)).2
      have h' := congrArg (· * 2 ^ k) h; dsimp only at h'
      rwa [Nat.div_mul_cancel ha', Nat.div_mul_cancel hb'] at h'
  have hs : (Icc 1 x).filter (fun n => ∃ m : ℕ, m.totient = n) ⊆
      (Icc 1 x).filter (2 ^ k ∣ ·) ∪ (few k ∅ (2 ^ k * x)).image Nat.totient := fun v hv => by
    obtain ⟨hvI, n, rfl⟩ := mem_filter.mp hv
    by_cases hn : k < n.primeFactors.card
    · exact mem_union_left _ (mem_filter.mpr ⟨hvI, h2pow hn⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hvI).1.trans (Nat.totient_le n),
        (hle (not_lt.mp hn)).trans (Nat.mul_le_mul_left _ (mem_Icc.mp hvI).2)⟩, by simpa using not_lt.mp hn⟩, rfl⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hmult card_image_le))

end OMA.E416

open OMA.E416 in
theorem OMA.solution : type_of% @Erdos416.erdos_416.variants.Pillai := by
  change Erdos416.V =o[atTop] (id : ℝ → ℝ)
  classical
  refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop (2 / c)).exists
  let d : ℕ := 2 ^ k
  have hd : 0 < d := by dsimp [d]; positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdc : (1 : ℝ) / d ≤ c / 2 := (div_le_iff₀ hdR).mpr (by have := (div_le_iff₀ hc).mp hk; push_cast [d]; linarith)
  have hfew := (tendsto_atTop_mono (fun x : ℝ => Nat.le_mul_of_pos_left ⌊x⌋₊ hd) tendsto_nat_floor_atTop).eventually
    (evFew k ∅ (c := c / (2 * d)) (by positivity))
  filter_upwards [hfew, eventually_ge_atTop (0 : ℝ)] with x hx hx0
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ Erdos416.V x), id_eq, Real.norm_of_nonneg hx0]
  have hc2 : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) / d := (le_div_iff₀ hdR).mpr (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d)
  calc Erdos416.V x ≤ ((⌊x⌋₊ / d : ℕ) : ℝ) + (few k ∅ (d * ⌊x⌋₊)).card := by exact_mod_cast countTot ⌊x⌋₊ k
    _ ≤ (⌊x⌋₊ : ℝ) / d + c / (2 * d) * ((d * ⌊x⌋₊ : ℕ) : ℝ) := add_le_add hc2 hx
    _ = (1 : ℝ) / d * ⌊x⌋₊ + c / 2 * ⌊x⌋₊ := by push_cast; field_simp
    _ ≤ c / 2 * ⌊x⌋₊ + c / 2 * ⌊x⌋₊ := add_le_add (mul_le_mul_of_nonneg_right hdc (by positivity)) le_rfl
    _ = c * ⌊x⌋₊ := by ring
    _ ≤ c * x := mul_le_mul_of_nonneg_left (Nat.floor_le hx0) hc.le
