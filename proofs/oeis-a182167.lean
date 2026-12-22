import OMAStatements.S_oeis_a182167
import Mathlib

namespace A182167

theorem cassini (R : Type*) [CommRing R] (n : ℕ) :
    (Nat.fib (n + 1) : R)^2 - (Nat.fib n : R) * (Nat.fib (n + 1) : R) -
      (Nat.fib n : R)^2 = (-1 : R)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 by omega, Nat.fib_add_two, Nat.cast_add, pow_succ]
    linear_combination -ih

def stepMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 1]

theorem stepMatrix_pow (R : Type*) [CommRing R] (n : ℕ) :
    stepMatrix R ^ (n + 1) =
      !![(Nat.fib n : R), (Nat.fib (n + 1) : R);
        (Nat.fib (n + 1) : R), (Nat.fib (n + 2) : R)] := by
  induction n with
  | zero => simp [stepMatrix]
  | succ n ih =>
    rw [show n.succ + 1 = (n + 1) + 1 by omega, pow_succ, ih, stepMatrix]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two]

theorem det_sub_one_of_pow_prime_eq_one (p : ℕ) [Fact p.Prime]
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : M ^ p = 1) :
    (M - 1).det = 0 := by
  have hp : (M - 1) ^ p = 0 := by
    rw [sub_pow_char_of_commute (p := p) (Commute.one_right M), h, one_pow, sub_self]
  have hd := congrArg Matrix.det hp
  rw [Matrix.det_pow, Matrix.det_zero] at hd
  exact eq_zero_of_pow_eq_zero hd

theorem det_step_sub_one (R : Type*) [CommRing R] (n : ℕ) :
    (stepMatrix R ^ (n + 1) - 1).det =
      (-1 : R)^(n + 1) + 1 - ((Nat.fib n : R) + (Nat.fib (n + 2) : R)) := by
  have hdet : (stepMatrix R).det = -1 := by simp [stepMatrix, Matrix.det_fin_two]
  have hpow := Matrix.det_pow (stepMatrix R) (n + 1)
  rw [hdet, stepMatrix_pow, Matrix.det_fin_two] at hpow
  rw [stepMatrix_pow, Matrix.det_fin_two]
  simp [Matrix.sub_apply] at hpow ⊢
  linear_combination hpow

theorem int_det_step_sub_one_ne_zero {t : ℕ} (ht : 0 < t) :
    (stepMatrix ℤ ^ t - 1).det ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [det_step_sub_one]
  cases n with
  | zero => norm_num
  | succ n =>
    have htrace : 3 ≤ Nat.fib (n + 1) + Nat.fib (n + 1 + 2) := by
      have ha := Nat.fib_mono (show 1 ≤ n + 1 by omega)
      have hb := Nat.fib_mono (show 3 ≤ n + 1 + 2 by omega)
      change 1 ≤ _ at ha
      change 2 ≤ _ at hb
      omega
    have habs : |(-1 : ℤ) ^ (n + 1 + 1)| = 1 := by simp [abs_pow]
    have hle : (-1 : ℤ) ^ (n + 1 + 1) ≤ 1 := le_trans (le_abs_self _) habs.le
    omega

theorem dvd_int_det_of_sampled_period (p : ℕ) [Fact p.Prime] {t : ℕ}
    (ht : 0 < t) (h : (stepMatrix (ZMod p) ^ p) ^ t = 1) :
    (p : ℤ) ∣ (stepMatrix ℤ ^ t - 1).det := by
  have hp : (stepMatrix (ZMod p) ^ t) ^ p = 1 := by
    rwa [← pow_mul, Nat.mul_comm, pow_mul]
  have hzero := det_sub_one_of_pow_prime_eq_one p _ hp
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  rw [det_step_sub_one] at hzero ⊢
  simpa using hzero

theorem sampled_periods_grow (bound : ℕ) :
    ∃ cutoff : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], cutoff < p →
      ∀ t : ℕ, 0 < t → (stepMatrix (ZMod p) ^ p) ^ t = 1 → bound < t := by
  refine ⟨(Finset.range (bound + 1)).sup
    (fun t => (stepMatrix ℤ ^ t - 1).det.natAbs), ?_⟩
  intro p hp hlarge t ht hperiod
  by_contra! hsmall
  have hd := dvd_int_det_of_sampled_period p ht hperiod
  have hle : p ≤ (stepMatrix ℤ ^ t - 1).det.natAbs := by
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (int_det_step_sub_one_ne_zero ht))
      (by simpa using Int.natAbs_dvd_natAbs.mpr hd)
  have hsup := Finset.le_sup
    (f := fun t => (stepMatrix ℤ ^ t - 1).det.natAbs)
    (Finset.mem_range.mpr (show t < bound + 1 by omega))
  omega

open Polynomial in
noncomputable def cassiniRoots {K : Type*} [Field K] (a c : K) : Finset K := by
  classical
  exact
  ((X^2 - C a * X - C (a^2 + c)).roots).toFinset

open Polynomial in
theorem cassiniRoots_card {K : Type*} [Field K] (a c : K) :
    (cassiniRoots a c).card ≤ 2 := by
  classical
  unfold cassiniRoots
  refine le_trans (Multiset.toFinset_card_le _) (card_roots' _ |>.trans ?_)
  compute_degree!

open Polynomial in
theorem mem_cassiniRoots {K : Type*} [Field K] {a b c : K}
    (h : b^2 - a*b - a^2 = c) : b ∈ cassiniRoots a c := by
  classical
  unfold cassiniRoots
  rw [Multiset.mem_toFinset, mem_roots]
  · simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    linear_combination h
  · intro he
    have hc := congrArg (fun q : K[X] => q.coeff 2) he
    simp only [coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at hc
    norm_num at hc

noncomputable def cassiniPairs {K : Type*} [Field K] (k : K) : Finset (K × K) := by
  classical
  exact ({k, -k} : Finset K).biUnion fun a =>
    ({1, -1} : Finset K).biUnion fun c => (cassiniRoots a c).image (Prod.mk a)

theorem cassiniPairs_card {K : Type*} [Field K] (k : K) :
    (cassiniPairs k).card ≤ 8 := by
  classical
  unfold cassiniPairs
  refine (Finset.card_biUnion_le_card_mul _ _ 4 ?_).trans ?_
  · intro a _
    refine (Finset.card_biUnion_le_card_mul _ _ 2 ?_).trans ?_
    · intro c _
      exact Finset.card_image_le.trans (cassiniRoots_card a c)
    · have h : ({(1 : K), -1} : Finset K).card ≤ 2 := Finset.card_le_two
      omega
  · have h : ({k, -k} : Finset K).card ≤ 2 := Finset.card_le_two
    omega

theorem fib_pair_mem_cassiniPairs {K : Type*} [Field K] {k : K} {n : ℕ}
    (h : (Nat.fib n : K) = k ∨ (Nat.fib n : K) = -k) :
    ((Nat.fib n : K), (Nat.fib (n + 1) : K)) ∈ cassiniPairs k := by
  classical
  unfold cassiniPairs
  refine Finset.mem_biUnion.mpr ⟨_, by simpa using h, ?_⟩
  refine Finset.mem_biUnion.mpr ⟨(-1 : K)^n, ?_, ?_⟩
  · rcases n.even_or_odd with he | ho
    · simp [he.neg_one_pow]
    · simp [ho.neg_one_pow]
  · exact Finset.mem_image.mpr ⟨_, mem_cassiniRoots (cassini K n), rfl⟩

theorem stepMatrix_pow_from_pair (R : Type*) [CommRing R] (n : ℕ) :
    stepMatrix R ^ n =
      !![(Nat.fib (n + 1) : R) - (Nat.fib n : R), (Nat.fib n : R);
        (Nat.fib n : R), (Nat.fib (n + 1) : R)] := by
  cases n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n =>
    rw [stepMatrix_pow]
    simp [Nat.fib_add_two]

theorem sampled_finite_order (p : ℕ) [Fact p.Prime] :
    IsOfFinOrder (stepMatrix (ZMod p) ^ p) := by
  have h : IsUnit (stepMatrix (ZMod p)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    simp [stepMatrix, Matrix.det_fin_two]
  exact (h.pow p).isOfFinOrder

theorem sampled_order_grows (bound : ℕ) :
    ∃ cutoff : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], cutoff < p →
      bound < orderOf (stepMatrix (ZMod p) ^ p) := by
  obtain ⟨cutoff, h⟩ := sampled_periods_grow bound
  exact ⟨cutoff, fun p _ hp =>
    h p hp _ (sampled_finite_order p).orderOf_pos (pow_orderOf_eq_one _)⟩

theorem sampled_residue_count (p : ℕ) [Fact p.Prime] (k : ZMod p) :
    ∃ residues : Finset ℕ, residues.card ≤ 8 ∧
      ∀ j : ℕ, ((Nat.fib (p * j) : ZMod p) = k ∨
          (Nat.fib (p * j) : ZMod p) = -k) →
        j % orderOf (stepMatrix (ZMod p) ^ p) ∈ residues := by
  classical
  let A := stepMatrix (ZMod p) ^ p
  let residues := (Finset.range (orderOf A)).filter fun i =>
    A ^ i ∈ (cassiniPairs k).image fun t =>
      (!![t.2 - t.1, t.1; t.1, t.2] : Matrix (Fin 2) (Fin 2) (ZMod p))
  refine ⟨residues, ?_, ?_⟩
  · have hcard : residues.card ≤ ((cassiniPairs k).image fun t =>
        (!![t.2 - t.1, t.1; t.1, t.2] : Matrix (Fin 2) (Fin 2) (ZMod p))).card := by
      apply Finset.card_le_card_of_injOn (fun i => A ^ i)
      · intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i hi j hj hij
        exact pow_injOn_Iio_orderOf
          (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
          (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hij
    exact hcard.trans (Finset.card_image_le.trans (cassiniPairs_card k))
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (sampled_finite_order p).orderOf_pos), ?_⟩
    rw [pow_mod_orderOf]
    refine Finset.mem_image.mpr ⟨_, fib_pair_mem_cassiniPairs hj, ?_⟩
    rw [← pow_mul, stepMatrix_pow_from_pair]

theorem sampled_value_residue_count (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∃ residues : Finset ℕ, residues.card ≤ 8 ∧
      ∀ j : ℕ, min (Nat.fib (p * j) % (p * j)) (p * j - Nat.fib (p * j) % (p * j)) = k →
        j % orderOf (stepMatrix (ZMod p) ^ p) ∈ residues := by
  obtain ⟨residues, hc, hr⟩ := sampled_residue_count p (k : ZMod p)
  refine ⟨residues, hc, fun j hj => hr j ?_⟩
  let n := p * j
  let r := Nat.fib n % n
  have hn : (n : ZMod p) = 0 := by simp [n, Nat.cast_mul]
  have hcast : (r : ZMod p) = (Nat.fib n : ZMod p) := by
    have h := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.mod_add_div (Nat.fib n) n)
    simpa [r, Nat.cast_add, Nat.cast_mul, hn] using h
  change min r (n - r) = k at hj
  change (Nat.fib n : ZMod p) = _ ∨ (Nat.fib n : ZMod p) = _
  rw [← hcast]
  rcases min_choice r (n - r) with h | h
  · exact Or.inl (congrArg (fun x : ℕ => (x : ZMod p)) (h.symm.trans hj))
  · have hk := congrArg (fun x : ℕ => (x : ZMod p)) (h.symm.trans hj)
    have hrn : r ≤ n := by
      by_cases hz : n = 0
      · simp [r, hz]
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hz)).le
    rw [Nat.cast_sub hrn, hn, zero_sub] at hk
    exact Or.inr (neg_eq_iff_eq_neg.mp hk)

theorem fibonacci_residue_cover (bound : ℕ) :
    ∃ cutoff : ℕ, ∀ p : ℕ, p.Prime → cutoff < p → ∀ k : ℕ,
      ∃ q : ℕ, ∃ residues : Finset ℕ,
        p * bound < q ∧ residues.card ≤ 8 ∧
        ∀ n : ℕ, p ∣ n →
          min (Nat.fib n % n) (n - Nat.fib n % n) = k → n % q ∈ residues := by
  obtain ⟨cutoff, hcut⟩ := sampled_order_grows bound
  refine ⟨cutoff, ?_⟩
  intro p hp hlarge k
  let : Fact p.Prime := ⟨hp⟩
  let period := orderOf (stepMatrix (ZMod p) ^ p)
  obtain ⟨residues, hc, hr⟩ := sampled_value_residue_count p k
  refine ⟨p * period, residues.image (p * ·),
    Nat.mul_lt_mul_of_pos_left (hcut p hlarge) hp.pos,
    Finset.card_image_le.trans hc, ?_⟩
  rintro n ⟨j, rfl⟩ h
  rw [Nat.mul_mod_mul_left]
  exact Finset.mem_image_of_mem _ (hr j h)

end A182167

open scoped BigOperators

namespace A182167

theorem residue_prefix_card (N q : ℕ) (residues : Finset ℕ) :
    ((Finset.range N).filter (fun n => n % q ∈ residues)).card ≤
      residues.card * (N / q + 1) := by
  classical
  rw [← Finset.card_range (N / q + 1), ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun n => (n % q, n / q))
  · intro n hn
    obtain ⟨hl, hm⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_product.mpr ⟨hm, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp hl).le))⟩
  · intro a _ b _ hab
    have hr : a % q = b % q := congrArg Prod.fst hab
    have hd : a / q = b / q := congrArg Prod.snd hab
    calc
      a = a % q + q * (a / q) := (Nat.mod_add_div a q).symm
      _ = b % q + q * (b / q) := by rw [hr, hd]
      _ = b := Nat.mod_add_div b q

theorem coprime_prefix_card (N q : ℕ) (hq : 0 < q) :
    ((Finset.range N).filter (fun n => q.Coprime n)).card ≤
      q.totient * (N / q + 1) := by
  rw [Nat.totient_eq_card_coprime]
  refine (Finset.card_le_card ?_).trans (residue_prefix_card N q _)
  intro n hn
  obtain ⟨hr, hc⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hr, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.mod_lt n hq), by
      rw [← Nat.coprime_add_iff_left (dvd_mul_right q (n / q)), Nat.mod_add_div]
      exact hc⟩⟩

theorem prime_product_factors (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).primeFactors = P := by
  ext p
  have hn : (∏ q ∈ P, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (hp q hq).ne_zero
  rw [Nat.mem_primeFactors_of_ne_zero hn]
  constructor
  · rintro ⟨hprime, hdvd⟩
    obtain ⟨q, hq, hd⟩ := (hprime.prime.dvd_finsetProd_iff id).mp hdvd
    exact (Nat.prime_dvd_prime_iff_eq hprime (hp q hq)).mp hd ▸ hq
  · intro h
    exact ⟨hp p h, Finset.dvd_prod_of_mem id h⟩

theorem avoid_prime_product_card (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (N : ℕ) :
    ((Finset.range N).filter (fun n => ∀ p ∈ P, ¬p ∣ n)).card ≤
      (∏ p ∈ P, p).totient * (N / (∏ p ∈ P, p) + 1) := by
  classical
  let q := ∏ p ∈ P, p
  have hq : 0 < q := Finset.prod_pos fun p hm => (hp p hm).pos
  have hc : ∀ n : ℕ, (∀ p ∈ P, ¬p ∣ n) ↔ q.Coprime n := by
    intro n
    constructor
    · intro hn
      by_contra hnc
      obtain ⟨p, hprime, hdq, hdn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      exact hn p (prime_product_factors P hp ▸ Nat.mem_primeFactors.mpr
        ⟨hprime, hdq, hq.ne'⟩) hdn
    · intro hn p hm hd
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨p, hp p hm, Finset.dvd_prod_of_mem id hm, hd⟩) hn
  simpa only [hc] using coprime_prefix_card N q hq

theorem prime_product_totient_bound (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) :
    ((∏ p ∈ P, p).totient : ℝ) ≤
      (∏ p ∈ P, p : ℕ) * Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) := by
  let q : ℕ := ∏ p ∈ P, p
  have h : (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
    have hr := Nat.totient_eq_mul_prod_factors q
    rw [prime_product_factors P hp] at hr
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using congrArg (fun x : ℚ => (x : ℝ)) hr
  change (q.totient : ℝ) ≤ (q : ℝ) * _
  rw [h, ← Finset.sum_neg_distrib, Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.prod_le_prod
  · intro p hm
    have hpos : (1 : ℝ) ≤ p := by exact_mod_cast (hp p hm).one_lt.le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hpos)
  · intro p _
    simpa [add_comm, sub_eq_add_neg] using Real.add_one_le_exp (-(p : ℝ)⁻¹)

theorem exists_large_prime_reciprocal_sum (cutoff : ℕ) (target : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ cutoff < p) ∧
      target < ∑ p ∈ P, (p : ℝ)⁻¹ := by
  classical
  by_contra! h
  let f : ℕ → ℝ := Set.indicator {p | Nat.Prime p} (fun p => (1 : ℝ) / p)
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (f := f)
    (c := target + ∑ p ∈ Finset.range (cutoff + 1), f p) ?_ ?_
  · intro p
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · intro N
    let P := (Finset.range N).filter (fun p => cutoff < p ∧ p.Prime)
    have hP : ∀ p ∈ P, p.Prime ∧ cutoff < p := by
      intro p hp
      exact (Finset.mem_filter.mp hp).2.symm
    have hsum : ∑ p ∈ P, f p = ∑ p ∈ P, (p : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [f, (hP p hp).1, one_div]
    have hrest : ∑ p ∈ (Finset.range N).filter (fun p => ¬(cutoff < p ∧ p.Prime)), f p ≤
        ∑ p ∈ Finset.range (cutoff + 1), f p := by
      calc
        _ = ∑ p ∈ (Finset.range N).filter (fun p => p ≤ cutoff ∧ p.Prime), f p := by
          simp only [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : p.Prime
          · simp [hp, not_lt]
          · simp [f, hp]
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2.1)
          · intro p _ _
            exact Set.indicator_nonneg (fun _ _ => by positivity) _
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.range N)
      (p := fun p => cutoff < p ∧ p.Prime) f
    change (∑ p ∈ P, f p) + _ = _ at hsplit
    rw [← hsplit, hsum]
    exact add_le_add (h P hP) hrest

theorem exists_controlled_prime_reciprocal_sum (cutoff : ℕ) {target : ℝ} (ht : 0 ≤ target) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ cutoff < p) ∧
      target ≤ (∑ p ∈ P, (p : ℝ)⁻¹) ∧ (∑ p ∈ P, (p : ℝ)⁻¹) ≤ target + 1 := by
  classical
  obtain ⟨P, hp, hs⟩ := exists_large_prime_reciprocal_sum cutoff target
  have trim (S : Finset ℕ) (hS : S ⊆ P) (hlarge : target ≤ ∑ p ∈ S, (p : ℝ)⁻¹) :
      ∃ T ⊆ S, target ≤ (∑ p ∈ T, (p : ℝ)⁻¹) ∧
        (∑ p ∈ T, (p : ℝ)⁻¹) ≤ target + 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨∅, Finset.Subset.rfl, hlarge, by simp; linarith⟩
    | insert p S hn ih =>
      by_cases h : target ≤ ∑ q ∈ S, (q : ℝ)⁻¹
      · obtain ⟨T, hT, hlow, hhigh⟩ := ih
          (Finset.Subset.trans (Finset.subset_insert p S) hS) h
        exact ⟨T, hT.trans (Finset.subset_insert p S), hlow, hhigh⟩
      · refine ⟨insert p S, Finset.Subset.rfl, hlarge, ?_⟩
        rw [Finset.sum_insert hn]
        have hpin : p ∈ P := hS (Finset.mem_insert_self _ _)
        have hple : (1 : ℝ) ≤ p := by exact_mod_cast (hp p hpin).1.one_lt.le
        exact add_le_add (inv_le_one_of_one_le₀ hple) (le_of_not_ge h) |>.trans_eq (add_comm _ _)
  obtain ⟨T, hT, hlow, hhigh⟩ := trim P Finset.Subset.rfl hs.le
  exact ⟨T, fun p h => hp p (hT h), hlow, hhigh⟩

theorem split_prefix_count (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (Q : ℕ → Prop) [DecidablePred Q] (q : ℕ → ℕ) (residues : ℕ → Finset ℕ)
    (hc : ∀ p ∈ P, (residues p).card ≤ 8)
    (hr : ∀ p ∈ P, ∀ n, p ∣ n → Q n → n % q p ∈ residues p) (N : ℕ) :
    ((Finset.range N).filter Q).card ≤
      (∏ p ∈ P, p).totient * (N / (∏ p ∈ P, p) + 1) +
        ∑ p ∈ P, 8 * (N / q p + 1) := by
  classical
  let avoid := (Finset.range N).filter (fun n => ∀ p ∈ P, ¬p ∣ n)
  let hits (p : ℕ) := (Finset.range N).filter (fun n => n % q p ∈ residues p)
  have hsub : (Finset.range N).filter Q ⊆ avoid ∪ P.biUnion hits := by
    intro n hn
    obtain ⟨hl, hQ⟩ := Finset.mem_filter.mp hn
    by_cases h : ∀ p ∈ P, ¬p ∣ n
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, h⟩)
    · push Not at h
      obtain ⟨p, hm, hd⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨p, hm, Finset.mem_filter.mpr ⟨hl, hr p hm n hd hQ⟩⟩)
  calc
    _ ≤ (avoid ∪ P.biUnion hits).card := Finset.card_le_card hsub
    _ ≤ avoid.card + (P.biUnion hits).card := Finset.card_union_le _ _
    _ ≤ _ := add_le_add (avoid_prime_product_card P hp N)
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p hm =>
        (residue_prefix_card N (q p) (residues p)).trans (Nat.mul_le_mul_right _ (hc p hm))))

theorem split_prefix_real_bound (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (Q : ℕ → Prop) [DecidablePred Q] (q : ℕ → ℕ) (residues : ℕ → Finset ℕ)
    (hc : ∀ p ∈ P, (residues p).card ≤ 8)
    (hr : ∀ p ∈ P, ∀ n, p ∣ n → Q n → n % q p ∈ residues p) (N : ℕ) :
    (((Finset.range N).filter Q).card : ℝ) ≤
      N * (Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) + ∑ p ∈ P, 8 / (q p : ℝ)) +
        ((∏ p ∈ P, p).totient : ℝ) + 8 * P.card := by
  let d : ℕ := ∏ p ∈ P, p
  have hd : (0 : ℝ) < d := by
    exact_mod_cast (Finset.prod_pos fun p hm => (hp p hm).pos : 0 < d)
  have hcount := split_prefix_count P hp Q q residues hc hr N
  calc
    _ ≤ (d.totient : ℝ) * ((↑(N / d : ℕ) : ℝ) + 1) +
        ∑ p ∈ P, (8 : ℝ) * ((↑(N / q p : ℕ) : ℝ) + 1) := by exact_mod_cast hcount
    _ ≤ (d.totient : ℝ) * ((N : ℝ) / d + 1) +
        ∑ p ∈ P, 8 * ((N : ℝ) / q p + 1) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl)
          (Nat.cast_nonneg _)
      · exact Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (add_le_add Nat.cast_div_le le_rfl) (by norm_num)
    _ = N * ((d.totient : ℝ) / d + ∑ p ∈ P, 8 / (q p : ℝ)) +
        (d.totient : ℝ) + 8 * P.card := by
      have hs : (∑ p ∈ P, 8 * ((N : ℝ) / q p + 1)) =
          (N : ℝ) * (∑ p ∈ P, 8 / (q p : ℝ)) + 8 * P.card := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          Finset.mul_sum, mul_one]
        rw [mul_comm (8 : ℝ) (P.card : ℝ)]
        congr 1
        exact Finset.sum_congr rfl fun p _ => by ring
      rw [hs]
      ring
    _ ≤ _ := by
      gcongr
      exact (div_le_iff₀ hd).mpr (by
        rw [mul_comm]
        exact prime_product_totient_bound P hp)

end A182167
open Filter Topology
open OMA.S_oeis_a182167 (a freq)

namespace A182167

theorem fibonacci_prefix_bound (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      (((Finset.range N).filter (fun n => a n = k)).card : ℝ) ≤ N * ρ + C := by
  let M : ℝ := 2 / ρ
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨B, hB⟩ := exists_nat_gt (16 * (M + 1) / ρ)
  have hBp : (0 : ℝ) < B := lt_trans (by positivity) hB
  obtain ⟨cutoff, hcover⟩ := fibonacci_residue_cover B
  obtain ⟨P, hp, hsumlo, hsumhi⟩ := exists_controlled_prime_reciprocal_sum cutoff hM.le
  have hlocal (p : ℕ) (hm : p ∈ P) :
      ∃ q : ℕ, ∃ residues : Finset ℕ,
        p * B < q ∧ residues.card ≤ 8 ∧
        ∀ n : ℕ, p ∣ n → a n = k → n % q ∈ residues :=
    hcover p (hp p hm).1 (hp p hm).2 k
  choose! q residues hq hc hr using hlocal
  let C : ℝ := ((∏ p ∈ P, p).totient : ℝ) + 8 * P.card
  refine ⟨C, by dsimp [C]; positivity, fun N => ?_⟩
  have hexp : Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) ≤ ρ / 2 := by
    calc
      _ ≤ Real.exp (-M) := Real.exp_le_exp.mpr (neg_le_neg hsumlo)
      _ = (Real.exp M)⁻¹ := Real.exp_neg M
      _ ≤ M⁻¹ := inv_anti₀ hM (by linarith [Real.add_one_le_exp M])
      _ = _ := by simp [M, div_eq_mul_inv, mul_comm]
  have hsum : ∑ p ∈ P, 8 / (q p : ℝ) ≤ ρ / 2 := by
    calc
      _ ≤ ∑ p ∈ P, (8 / (B : ℝ)) * (p : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro p hm
        have hprod : (p : ℝ) * B ≤ q p := by exact_mod_cast (hq p hm).le
        have hpp : 0 < (p : ℝ) := by exact_mod_cast (hp p hm).1.pos
        calc
          _ ≤ 8 / ((p : ℝ) * B) := div_le_div_of_nonneg_left (by norm_num)
            (mul_pos hpp hBp) hprod
          _ = _ := by ring
      _ ≤ (8 / (B : ℝ)) * (M + 1) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsumhi (by positivity)
      _ ≤ _ := by
        have hmul := (div_lt_iff₀ hρ).mp hB
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hBp).mpr
        linarith
  refine (split_prefix_real_bound P (fun p hm => (hp p hm).1)
    (fun n => a n = k) q residues hc hr N).trans ?_
  have hcoeff : Real.exp (-(∑ p ∈ P, (p : ℝ)⁻¹)) +
      ∑ p ∈ P, 8 / (q p : ℝ) ≤ ρ := by linarith
  have := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg N)
  dsimp [C]
  linarith

theorem fibonacci_frequency_zero (k : ℕ) :
    Tendsto (fun N : ℕ => (freq k (N + 1) : ℝ) / (N + 1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := fibonacci_prefix_bound k (show 0 < ε / 4 by positivity)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨K, fun N hN => ?_⟩
  have hc : (freq k (N + 1) : ℝ) ≤ (N + 2 : ℕ) * (ε / 4) + C := by
    refine le_trans ?_ (hbound (N + 2))
    exact_mod_cast Finset.card_le_card (show
      (Finset.Icc 1 (N + 1)).filter (fun n => a n = k) ⊆
        (Finset.range (N + 2)).filter (fun n => a n = k) from by
          intro n hn
          obtain ⟨hn, hk⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2), hk⟩)
  have hNreal : (K : ℝ) ≤ N := by exact_mod_cast hN
  have hlarge : 2 * C < (N : ℝ) * ε :=
    (div_lt_iff₀ hε).mp (hK.trans_le hNreal)
  have hden : 0 < (N : ℝ) + 1 := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hden]
  push_cast at hc
  nlinarith

end A182167

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a182167.main) := by
  intro h
  obtain ⟨i, hi⟩ := h 4 (fun m => by
    rw [(A182167.fibonacci_frequency_zero 4).limsup_eq,
      (A182167.fibonacci_frequency_zero m).limsup_eq])
  by_cases hsmall : i ≤ 4
  · interval_cases i <;> norm_num [Nat.fib] at hi
  · have hbig := Nat.fib_mono (show 5 ≤ i by omega)
    change 5 ≤ Nat.fib i at hbig
    omega
