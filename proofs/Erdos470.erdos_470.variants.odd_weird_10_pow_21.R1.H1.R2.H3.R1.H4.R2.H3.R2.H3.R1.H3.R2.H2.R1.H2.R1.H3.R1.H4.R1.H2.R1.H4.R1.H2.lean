import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime

/-
# Odd weird numbers below 10^21: branch [(3, 1), (5, 2), (7, 1), (23, e)] with 5 primes >= 265

Closes hypothesis H2 of reduction
Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H4.R1.
Using the divisor subset-sum interval [18, 449] of 525 lifted across all six remaining prime
powers, any odd weird candidate must have excess E = sigma(n) - 2*n in {2, 14}. Divisibility by
3 and 7 eliminates e = 1, 3 and rules out E = 2 at e = 2; the remaining three finite families
(e = 4, e = 2 squarefree tail, and e = 2 with one squared prime) are discharged by a certified
recursive modular search.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H4.R1.H2
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/70459e3ad481f061590ff338c1d2e8a40ebc2066/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H3.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.lean (via LTS Wiki)
-- Reuses the bitmask subset-sum and excess-not-weird framework, extended with prime-power interval lifting and modular recursive search.

open scoped BigOperators
open ArithmeticFunction

namespace OMA.E470_525_23_265

private def isSubsetSum (Dset : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ Dset, ∑ d ∈ s, d = x

private lemma isSubsetSum_mono {D1 D2 : Finset ℕ} {x : ℕ} (h : D1 ⊆ D2)
    (hx : isSubsetSum D1 x) : isSubsetSum D2 x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩

private lemma isSubsetSum_add_disj {D1 D2 : Finset ℕ} {x y : ℕ}
    (hdisj : Disjoint D1 D2) (hx : isSubsetSum D1 x) (hy : isSubsetSum D2 y) :
    isSubsetSum (D1 ∪ D2) (x + y) := by
  rcases hx with ⟨s1, hs1, hsum1⟩
  rcases hy with ⟨s2, hs2, hsum2⟩
  refine ⟨s1 ∪ s2, Finset.union_subset_union hs1 hs2, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hs1 hs2 hdisj), hsum1, hsum2]

private lemma isSubsetSum_image_mul {Dset : Finset ℕ} {p x : ℕ} (hp : 0 < p)
    (hx : isSubsetSum Dset x) : isSubsetSum (Dset.image (p * ·)) (p * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (p * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), ← Finset.mul_sum, hsum]

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private lemma subsetMask_sound : ∀ (l : List ℕ), l.Nodup →
    ∀ x : ℕ, (subsetMask l).testBit x = true → isSubsetSum l.toFinset x
  | [], _, x, hx => by
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [subsetMask, Nat.testBit_one_eq_true_iff_self_eq_zero] at hx
    subst hx0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, x, hx => by
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at hx
    rcases hx with h1 | ⟨hge, h2⟩
    · exact isSubsetSum_mono (by intro z hz; simp [List.mem_toFinset.mp hz])
        (subsetMask_sound ds hnd.2 x h1)
    · obtain ⟨s, hs, hsum⟩ := subsetMask_sound ds hnd.2 (x - d) h2
      have hd_not : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · simp
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hs hz)))
      · rw [Finset.sum_insert hd_not, hsum]
        omega

private def baseList525 : List ℕ := [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175]

private theorem base525_nodup : baseList525.Nodup := by decide +kernel
private theorem base525_dvd : baseList525.all (fun d => 525 % d == 0) = true := by decide +kernel
private theorem base525_cov_bool :
    (List.range' 18 (449 - 18 + 1)).all (fun x => (subsetMask baseList525).testBit x) = true := by
  decide +kernel

private theorem even_lt_18_bool :
    (List.range' 1 8).all (fun t =>
      (2 * t == 2) || (2 * t == 14) || (subsetMask baseList525).testBit (2 * t)) = true := by
  decide +kernel

private lemma base525_sub_divisors : baseList525.toFinset ⊆ (525 : ℕ).divisors := by
  intro d hd
  rw [Nat.mem_divisors]
  exact ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp base525_dvd d (List.mem_toFinset.mp hd))),
    by decide⟩

private lemma base525_cov (x : ℕ) (h1 : 18 ≤ x) (h2 : x ≤ 449) :
    isSubsetSum (525 : ℕ).divisors x := by
  have hmem : x ∈ List.range' 18 (449 - 18 + 1) := by
    rw [List.mem_range'_1]
    omega
  exact isSubsetSum_mono base525_sub_divisors
    (subsetMask_sound baseList525 base525_nodup x (List.all_eq_true.mp base525_cov_bool x hmem))

private lemma even_lt_18_cases (x : ℕ) (hx_pos : 0 < x) (hx_lt : x < 18) (hx_even : Even x) :
    x = 2 ∨ x = 14 ∨ isSubsetSum (525 : ℕ).divisors x := by
  rcases hx_even with ⟨t, ht⟩
  have ht_mem : t ∈ List.range' 1 8 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp even_lt_18_bool t ht_mem
  have hx_eq : x = 2 * t := by omega
  rw [hx_eq]
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h2 | h14) | hbit
  · exact Or.inl h2
  · exact Or.inr (Or.inl h14)
  · exact Or.inr (Or.inr (isSubsetSum_mono base525_sub_divisors
      (subsetMask_sound baseList525 base525_nodup (2 * t) hbit)))

private lemma sum_properDivisors_add_self (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i := by
  have heq : n.divisors.erase n = n.properDivisors := by
    ext d
    simp only [Finset.mem_erase, Nat.mem_divisors, Nat.mem_properDivisors]
    constructor
    · rintro ⟨hne, hdvd, _⟩
      exact ⟨hdvd, lt_of_le_of_ne (Nat.le_of_dvd hn hdvd) hne⟩
    · rintro ⟨hdvd, hlt⟩
      exact ⟨ne_of_lt hlt, hdvd, hn.ne'⟩
  rw [← heq]
  exact Finset.sum_erase_add n.divisors (fun i => i) (Nat.mem_divisors_self n hn.ne')

private lemma not_weird_of_subsetSum_excess (n : ℕ) (hn : 0 < n) (hw : n.Weird)
    (hsum_lt : ∑ i ∈ n.divisors, i < 3 * n)
    (hex : isSubsetSum n.divisors ((∑ i ∈ n.divisors, i) - 2 * n)) : False := by
  have hab : n.Abundant := hw.1
  have hnotpp : ¬ n.Pseudoperfect := hw.2
  have hdiv_eq : ∑ i ∈ n.properDivisors, i + n = ∑ i ∈ n.divisors, i :=
    sum_properDivisors_add_self n hn
  have hR_lt : (∑ i ∈ n.divisors, i) - 2 * n < n := by omega
  rcases hex with ⟨s, hs, hssum⟩
  have hn_not_s : n ∉ s := by
    intro hmem
    have hle : n ≤ ∑ i ∈ s, i := Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hs_prop : s ⊆ n.properDivisors := by
    intro d hd
    have hmem : d ∈ n.divisors := hs hd
    have hdne : d ≠ n := fun h => hn_not_s (h ▸ hd)
    rw [Nat.mem_properDivisors]
    have hdiv := Nat.mem_divisors.mp hmem
    exact ⟨hdiv.1, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv.1) hdne⟩
  apply hnotpp
  refine ⟨hn, n.properDivisors \ s, Finset.sdiff_subset, ?_⟩
  have hadd := Finset.sum_sdiff hs_prop (f := id)
  simp only [id_eq] at hadd
  have hab' : n < ∑ i ∈ n.properDivisors, i := hab
  omega

private lemma sigma_lt_two_of_proper_dvd {n d : ℕ}
    (hprim : ∀ x ∈ n.properDivisors, x.Deficient) (hdvd : d ∣ n) (hlt : d < n) :
    sigma 1 d < 2 * d := by
  have hdef : d.Deficient := hprim d (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
  have h2 : ∑ i ∈ d.properDivisors, i < d := hdef
  have hd_pos : 0 < d := by omega
  have h1 := sum_properDivisors_add_self d hd_pos
  rw [sigma_one_apply]
  omega

private lemma sigma_mul {a b : ℕ} (h : Nat.Coprime a b) : sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ (a + 1)) = 1 + p * sigma 1 (p ^ a) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  simp only [pow_zero, pow_succ', ← Finset.mul_sum]
  ring

private lemma sigma_prime_pow_ge {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) :
    p + 1 ≤ sigma 1 (p ^ a) := by
  rcases Nat.exists_eq_add_of_le ha with ⟨k, rfl⟩
  induction k with
  | zero =>
    rw [add_zero, sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one]
    omega
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, sigma_prime_pow_succ hp]
    have ih' := ih (by omega)
    have h2 : 2 ≤ p := hp.two_le
    nlinarith

private lemma sigma_prime_pow_mul_sub_lt {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * sigma 1 (p ^ a) < p * p ^ a := by
  have heq : (p - 1) * sigma 1 (p ^ a) + 1 = p ^ (a + 1) := by
    induction a with
    | zero =>
      rw [pow_zero, pow_one, sigma_one_apply]
      simp only [Nat.divisors_one, Finset.sum_singleton, mul_one]
      have := hp.two_le
      omega
    | succ a ih =>
      rw [sigma_prime_pow_succ hp, mul_add, mul_one, ← mul_assoc, mul_comm (p - 1) p, mul_assoc]
      have h1 : p * ((p - 1) * sigma 1 (p ^ a)) + p = p * p ^ (a + 1) := by
        calc p * ((p - 1) * sigma 1 (p ^ a)) + p
            = p * ((p - 1) * sigma 1 (p ^ a) + 1) := by ring
          _ = p * p ^ (a + 1) := by rw [ih]
      have h2 := hp.two_le
      rw [pow_succ']
      omega
  rw [pow_succ'] at heq
  omega

private lemma lift_prime_pow {B p a L U : ℕ} (hB : 0 < B) (hp : p.Prime) (hndvd : ¬ p ∣ B)
    (ha : 1 ≤ a) (hL : 1 ≤ L) (hfit : L * (p + 1) ≤ U + 1)
    (hcov : ∀ x, L ≤ x → x ≤ U → isSubsetSum B.divisors x) :
    ∀ x, L ≤ x → x ≤ U * sigma 1 (p ^ a) → isSubsetSum (B * p ^ a).divisors x := by
  rcases Nat.exists_eq_add_of_le ha with ⟨k, rfl⟩
  induction k with
  | zero =>
    rw [add_zero, pow_one]
    have hsig : sigma 1 p = p + 1 := by
      rw [sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]; ring
    rw [hsig]
    have hdisj : Disjoint B.divisors (B.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hz1).1)
    have hsub : B.divisors ∪ B.divisors.image (p * ·) ⊆ (B * p).divisors := by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        rw [Nat.mem_divisors] at hz ⊢
        exact ⟨dvd_trans hz.1 (dvd_mul_right B p), Nat.mul_ne_zero (by omega) hp.ne_zero⟩
      · intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [Nat.mem_divisors] at hy ⊢
        exact ⟨mul_comm p y ▸ Nat.mul_dvd_mul_right hy.1 p, Nat.mul_ne_zero (by omega) hp.ne_zero⟩
    intro x hxL hxU
    by_cases hle : x ≤ U
    · exact isSubsetSum_mono (Finset.subset_union_left.trans hsub) (hcov x hxL hle)
    · set y : ℕ := min U ((x - L) / p)
      have hLU : L ≤ U := by nlinarith [hp.two_le]
      have hdiv_ge : L ≤ (x - L) / p := by
        rw [Nat.le_div_iff_mul_le hp.pos]
        have hfit' : L * p + L ≤ U + 1 := by linarith
        omega
      have hyL : L ≤ y := le_min hLU hdiv_ge
      have hyU : y ≤ U := min_le_left _ _
      have hpy_le : p * y ≤ x - L :=
        le_trans (Nat.mul_le_mul_left p (min_le_right _ _)) (Nat.mul_div_le (x - L) p)
      set r : ℕ := x - p * y
      have hrL : L ≤ r := by omega
      have hrU : r ≤ U := by
        by_cases hmin : U ≤ (x - L) / p
        · have hy_eq : y = U := min_eq_left hmin
          rw [show r = x - p * U by simp [r, hy_eq]]
          have hmul : U * (p + 1) = U + p * U := by ring
          omega
        · have hy_eq : y = (x - L) / p := min_eq_right (le_of_not_ge hmin)
          have hmod : (x - L) % p < p := Nat.mod_lt _ hp.pos
          have hdm : p * ((x - L) / p) + (x - L) % p = x - L := Nat.div_add_mod (x - L) p
          have hr_eq : r = L + (x - L) % p := by dsimp only [r]; rw [hy_eq]; omega
          nlinarith
      have hsum_eq : r + p * y = x := by omega
      rw [← hsum_eq]
      exact isSubsetSum_mono hsub
        (isSubsetSum_add_disj hdisj (hcov r hrL hrU) (isSubsetSum_image_mul hp.pos (hcov y hyL hyU)))
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega, sigma_prime_pow_succ hp]
    set U1 : ℕ := U * sigma 1 (p ^ (1 + k))
    have hdisj : Disjoint B.divisors ((B * p ^ (1 + k)).divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz2
      rcases hz2 with ⟨y, _, rfl⟩
      exact hndvd (dvd_trans (dvd_mul_right p y) (Nat.mem_divisors.mp hz1).1)
    have hsub : B.divisors ∪ (B * p ^ (1 + k)).divisors.image (p * ·) ⊆
        (B * p ^ ((1 + k) + 1)).divisors := by
      refine Finset.union_subset ?_ ?_
      · intro z hz
        rw [Nat.mem_divisors] at hz ⊢
        exact ⟨dvd_trans hz.1 (dvd_mul_right B _),
          Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
      · intro z hz
        rw [Finset.mem_image] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [Nat.mem_divisors] at hy ⊢
        refine ⟨?_, Nat.mul_ne_zero (by omega) (pow_ne_zero _ hp.ne_zero)⟩
        have hmul : B * p ^ ((1 + k) + 1) = p * (B * p ^ (1 + k)) := by rw [pow_succ']; ring
        rw [hmul]
        exact Nat.mul_dvd_mul_left p hy.1
    intro x hxL hxU
    by_cases hle : x ≤ U
    · exact isSubsetSum_mono (Finset.subset_union_left.trans hsub) (hcov x hxL hle)
    · set y : ℕ := min U1 ((x - L) / p)
      have hsig_ge : 1 ≤ sigma 1 (p ^ (1 + k)) :=
        le_trans (by omega) (sigma_prime_pow_ge hp (by omega))
      have hLU : L ≤ U := by nlinarith [hp.two_le]
      have hLU1 : L ≤ U1 := le_trans hLU (Nat.le_mul_of_pos_right U (by omega))
      have hdiv_ge : L ≤ (x - L) / p := by
        rw [Nat.le_div_iff_mul_le hp.pos]
        have hfit' : L * p + L ≤ U + 1 := by linarith
        omega
      have hyL : L ≤ y := le_min hLU1 hdiv_ge
      have hyU : y ≤ U1 := min_le_left _ _
      have hpy_le : p * y ≤ x - L :=
        le_trans (Nat.mul_le_mul_left p (min_le_right _ _)) (Nat.mul_div_le (x - L) p)
      set r : ℕ := x - p * y
      have hrL : L ≤ r := by omega
      have hrU : r ≤ U := by
        by_cases hmin : U1 ≤ (x - L) / p
        · have hy_eq : y = U1 := min_eq_left hmin
          rw [show r = x - p * U1 by simp [r, hy_eq]]
          have hmul : U * (1 + p * sigma 1 (p ^ (1 + k))) = U + p * U1 := by dsimp [U1]; ring
          omega
        · have hy_eq : y = (x - L) / p := min_eq_right (le_of_not_ge hmin)
          have hmod : (x - L) % p < p := Nat.mod_lt _ hp.pos
          have hdm : p * ((x - L) / p) + (x - L) % p = x - L := Nat.div_add_mod (x - L) p
          have hr_eq : r = L + (x - L) % p := by dsimp only [r]; rw [hy_eq]; omega
          nlinarith
      have hsum_eq : r + p * y = x := by omega
      rw [← hsum_eq]
      exact isSubsetSum_mono hsub
        (isSubsetSum_add_disj hdisj (hcov r hrL hrU) (isSubsetSum_image_mul hp.pos (ih (by omega) y hyL hyU)))

private def good1List : List ℕ :=
  [271, 277, 283, 307, 313, 331, 337, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547,
   571, 577, 601, 607, 613, 631, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853,
   877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123,
   1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381]

private def good2List : List ℕ :=
  [269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467,
   479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647, 653, 659, 677,
   683, 701, 719, 743]

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

private lemma isStrictSorted_pairwise : ∀ l : List ℕ, isStrictSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := isStrictSorted_pairwise (b :: rest) h.2
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨?_, List.pairwise_cons.mpr hp⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (hp.1 x hx)

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
private def B21 : ℕ := 1000000000000000000000

private theorem B21_eq : B21 = 10 ^ 21 := by decide +kernel

private theorem smallPrimes_bounds :
    smallPrimes.all (fun d => decide (2 ≤ d ∧ d < 265)) = true := by decide +kernel

private lemma not_smallPrimes_dvd {p : ℕ} (hp : p.Prime) (hlo : 265 ≤ p) :
    smallPrimes.any (fun d => p % d == 0) = false := by
  rw [List.any_eq_false]
  intro d hd
  have hbd := decide_eq_true_eq.mp (List.all_eq_true.mp smallPrimes_bounds d hd)
  simp only [beq_iff_eq]
  intro hmod
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private theorem good1List_sorted : isStrictSorted good1List = true := by decide +kernel
private theorem good1List_pos : good1List.all (fun p => decide (0 < p)) = true := by decide +kernel

private theorem good1_complete_bool :
    (List.range' 265 (1387 - 265)).all (fun p =>
      (p % 3 != 1) || (p % 5 == 4) || (p % 23 == 22) ||
        good1List.elem p || smallPrimes.any (fun d => p % d == 0)) = true := by
  decide +kernel

private theorem good2_complete_bool :
    (List.range' 265 (744 - 265)).all (fun p =>
      (p % 3 != 2) || good2List.elem p || smallPrimes.any (fun d => p % d == 0)) = true := by
  decide +kernel

private lemma mem_good1List {p : ℕ} (hp : p.Prime) (hlo : 265 ≤ p) (hhi : p < 1387)
    (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) (h23 : p % 23 ≠ 22) : p ∈ good1List := by
  have hmem : p ∈ List.range' 265 (1387 - 265) := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp good1_complete_bool p hmem
  rw [not_smallPrimes_dvd hp hlo, Bool.or_false] at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.elem_eq_mem, decide_eq_true_eq] at h
  rcases h with (((h3' | h5') | h23') | hin)
  · exact absurd h3 h3'
  · exact absurd h5' h5
  · exact absurd h23' h23
  · exact hin

private lemma mem_good2List {p : ℕ} (hp : p.Prime) (hlo : 265 ≤ p) (hhi : p < 744)
    (h3 : p % 3 = 2) : p ∈ good2List := by
  have hmem : p ∈ List.range' 265 (744 - 265) := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp good2_complete_bool p hmem
  rw [not_smallPrimes_dvd hp hlo, Bool.or_false] at h
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, List.elem_eq_mem, decide_eq_true_eq] at h
  rcases h with h3' | hin
  · exact absurd h3 h3'
  · exact hin

private lemma good1_ge_271 {p : ℕ} (hp : p.Prime) (hlo : 265 ≤ p)
    (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) (h23 : p % 23 ≠ 22) : 271 ≤ p := by
  by_contra! hlt
  have hmem := mem_good1List hp hlo (by omega) h3 h5 h23
  have hmin : good1List.all (fun x => decide (271 ≤ x)) = true := by decide +kernel
  have := List.all_eq_true.mp hmin p hmem
  simp only [decide_eq_true_eq] at this
  omega

private lemma good1_next_277 {p : ℕ} (hp : p.Prime) (hgt : 271 < p)
    (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) (h23 : p % 23 ≠ 22) : 277 ≤ p := by
  by_contra! hlt
  have hmem := mem_good1List hp (by omega) (by omega) h3 h5 h23
  have hchk : good1List.all (fun x => decide (x ≤ 271 ∨ 277 ≤ x)) = true := by decide +kernel
  have := List.all_eq_true.mp hchk p hmem
  simp only [decide_eq_true_eq] at this
  omega

private lemma good1_next_283 {p : ℕ} (hp : p.Prime) (hgt : 277 < p)
    (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) (h23 : p % 23 ≠ 22) : 283 ≤ p := by
  by_contra! hlt
  have hmem := mem_good1List hp (by omega) (by omega) h3 h5 h23
  have hchk : good1List.all (fun x => decide (x ≤ 277 ∨ 283 ≤ x)) = true := by decide +kernel
  have := List.all_eq_true.mp hchk p hmem
  simp only [decide_eq_true_eq] at this
  omega

private lemma good1_next_307 {p : ℕ} (hp : p.Prime) (hgt : 283 < p)
    (h3 : p % 3 = 1) (h5 : p % 5 ≠ 4) (h23 : p % 23 ≠ 22) : 307 ≤ p := by
  by_contra! hlt
  have hmem := mem_good1List hp (by omega) (by omega) h3 h5 h23
  have hchk : good1List.all (fun x => decide (x ≤ 283 ∨ 307 ≤ x)) = true := by decide +kernel
  have := List.all_eq_true.mp hchk p hmem
  simp only [decide_eq_true_eq] at this
  omega

private lemma good2_ge_269 {p : ℕ} (hp : p.Prime) (hlo : 265 ≤ p) (h3 : p % 3 = 2) : 269 ≤ p := by
  by_contra! hlt
  have hmem := mem_good2List hp hlo (by omega) h3
  have hmin : good2List.all (fun x => decide (269 ≤ x)) = true := by decide +kernel
  have := List.all_eq_true.mp hmin p hmem
  simp only [decide_eq_true_eq] at this
  omega

private def checkLeaf (A S p : ℕ) (Es : List ℕ) : Bool :=
  decide (2 * A ≤ S) ||
    let D := 2 * A - S
    Es.all fun E =>
      decide (S ≤ E) ||
        ((S - E) % D != 0) ||
          let q := (S - E) / D
          decide (q ≤ p) || decide (B21 ≤ A * q)

private def checkRec : ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, _, _, [], _ => true
  | 0, _, _, _, _ => true
  | k + 1, A, S, p :: rest, Es =>
      let pk := p ^ (k + 2)
      if B21 ≤ A * pk then true
      else if S * (p + 1) ^ (k + 2) ≤ 2 * A * pk then true
      else
        let okHead :=
          match k with
          | 0 => checkLeaf (A * p) (S * (p + 1)) p Es
          | k' + 1 => checkRec (k' + 1) (A * p) (S * (p + 1)) rest Es
        okHead && checkRec (k + 1) A S rest Es

private lemma list_prod_ge_pow : ∀ (ps : List ℕ) (p : ℕ),
    (∀ x ∈ ps, p ≤ x) → p ^ ps.length ≤ ps.prod
  | [], _, _ => by simp
  | x :: xs, p, h => by
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x (by simp))
      (list_prod_ge_pow xs p (fun y hy => h y (by simp [hy])))

private lemma list_ratio_prod_le : ∀ (ps : List ℕ) (p : ℕ),
    (∀ x ∈ ps, p ≤ x) →
    (ps.map (· + 1)).prod * p ^ ps.length ≤ (p + 1) ^ ps.length * ps.prod
  | [], _, _ => by simp
  | x :: xs, p, h => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have h1 : (x + 1) * p ≤ (p + 1) * x := by
      have hx : p ≤ x := h x (by simp)
      nlinarith
    have h2 := list_ratio_prod_le xs p (fun y hy => h y (by simp [hy]))
    calc (x + 1) * (xs.map (· + 1)).prod * (p * p ^ xs.length)
        = ((x + 1) * p) * ((xs.map (· + 1)).prod * p ^ xs.length) := by ring
      _ ≤ ((p + 1) * x) * ((p + 1) ^ xs.length * xs.prod) := Nat.mul_le_mul h1 h2
      _ = (p + 1) * (p + 1) ^ xs.length * (x * xs.prod) := by ring

private lemma checkLeaf_sound {A S p q E : ℕ} {Es : List ℕ}
    (hchk : checkLeaf A S p Es = true)
    (hE_mem : E ∈ Es) (hdef : S < 2 * A) (hpq : p < q)
    (hbound : A * q < 10 ^ 21) (hid : 2 * (A * q) + E = S * (q + 1)) : False := by
  unfold checkLeaf at hchk
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with hge | hall
  · omega
  · have hE := List.all_eq_true.mp hall E hE_mem
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hE
    set D : ℕ := 2 * A - S
    have hD_pos : 0 < D := by omega
    have hDq : D * q + E = S := by
      have : S * (q + 1) = S * q + S := by ring
      have : 2 * (A * q) = (S + D) * q := by
        have h2A : 2 * A = S + D := by omega
        calc 2 * (A * q) = (2 * A) * q := by ring
          _ = (S + D) * q := by rw [h2A]
      nlinarith
    have hE_lt : E < S := by nlinarith
    have hsub : S - E = D * q := by omega
    have hmod : (S - E) % D = 0 := by rw [hsub, Nat.mul_mod_right]
    have hdiv : (S - E) / D = q := by rw [hsub, Nat.mul_div_cancel_left q hD_pos]
    rcases hE with (hSE | hne) | (hle | hge)
    · omega
    · exact hne hmod
    · rw [hdiv] at hle; omega
    · rw [hdiv, B21_eq] at hge; omega

private lemma checkRec_sound : ∀ (L : List ℕ),
    L.Pairwise (· < ·) → (∀ x ∈ L, 0 < x) →
    ∀ (k A S : ℕ) (ps : List ℕ) (q E : ℕ) (Es : List ℕ),
      0 < A → 0 < E →
      checkRec (k + 1) A S L Es = true →
      ps.length = k + 1 →
      ps.Pairwise (· < ·) →
      (∀ x ∈ ps, x ∈ L) →
      (∀ x ∈ ps, x < q) →
      E ∈ Es →
      A * ps.prod * q < 10 ^ 21 →
      2 * (A * ps.prod * q) + E = S * (ps.map (· + 1)).prod * (q + 1) →
      S * (ps.map (· + 1)).prod < 2 * (A * ps.prod) →
      False
  | [], _, _, k, _, _, ps, _, _, _, _, _, _, hlen, _, hin, _, _, _, _, _ => by
    cases ps with
    | nil => simp at hlen
    | cons p1 _ => exact List.not_mem_nil (hin p1 (by simp))
  | p :: rest, hsorted, hpos, k, A, S, ps, q, E, Es, hA_pos, hE_pos,
      hchk, hlen, hp_pw, hin, hlt_q, hE_mem, hbound, hid, hdef => by
    rw [List.pairwise_cons] at hsorted
    have hp_pos : 0 < p := hpos p (by simp)
    have hrest_pos : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (by simp [hx])
    have hall_ge : ∀ x ∈ ps, p ≤ x := by
      intro x hx
      have hmem := hin x hx
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact le_rfl
      · exact le_of_lt (hsorted.1 x hmem)
    cases ps with
    | nil => simp at hlen
    | cons p1 ps' =>
      have hp1_ge : p ≤ p1 := hall_ge p1 (by simp)
      have hp_lt_q : p < q := lt_of_le_of_lt hp1_ge (hlt_q p1 (by simp))
      unfold checkRec at hchk
      dsimp only at hchk
      split_ifs at hchk with hcut1 hcut2
      · rw [B21_eq] at hcut1
        have hprod_ge : p ^ (k + 1) ≤ (p1 :: ps').prod := by
          rw [← hlen]
          exact list_prod_ge_pow (p1 :: ps') p hall_ge
        have htot : A * p ^ (k + 2) ≤ A * (p1 :: ps').prod * q := by
          calc A * p ^ (k + 2) = A * p ^ (k + 1) * p := by rw [pow_succ]; ring
            _ ≤ A * (p1 :: ps').prod * q :=
              Nat.mul_le_mul (Nat.mul_le_mul_left A hprod_ge) (le_of_lt hp_lt_q)
        omega
      · have hr1 : ((p1 :: ps').map (· + 1)).prod * p ^ (k + 1) ≤
            (p + 1) ^ (k + 1) * (p1 :: ps').prod := by
          rw [← hlen]
          exact list_ratio_prod_le (p1 :: ps') p hall_ge
        have hr2 : (q + 1) * p ≤ (p + 1) * q := by nlinarith
        have hr3 : S * ((p1 :: ps').map (· + 1)).prod * (q + 1) * p ^ (k + 2) ≤
            2 * (A * (p1 :: ps').prod * q) * p ^ (k + 2) := by
          calc S * ((p1 :: ps').map (· + 1)).prod * (q + 1) * p ^ (k + 2)
              = S * ((((p1 :: ps').map (· + 1)).prod * p ^ (k + 1)) * ((q + 1) * p)) := by
                  rw [pow_succ]; ring
            _ ≤ S * (((p + 1) ^ (k + 1) * (p1 :: ps').prod) * ((p + 1) * q)) :=
                  Nat.mul_le_mul_left S (Nat.mul_le_mul hr1 hr2)
            _ = (S * (p + 1) ^ (k + 2)) * ((p1 :: ps').prod * q) := by
                  rw [pow_succ]; ring
            _ ≤ (2 * A * p ^ (k + 2)) * ((p1 :: ps').prod * q) :=
                  Nat.mul_le_mul_right _ hcut2
            _ = 2 * (A * (p1 :: ps').prod * q) * p ^ (k + 2) := by ring
        have hpow_pos : 0 < p ^ (k + 2) := pow_pos hp_pos _
        have hle := Nat.le_of_mul_le_mul_right hr3 hpow_pos
        omega
      · rw [Bool.and_eq_true] at hchk
        rcases hchk with ⟨hokHead, hokRest⟩
        rw [List.pairwise_cons] at hp_pw
        by_cases heq : p1 = p
        · subst p1
          cases k with
          | zero =>
            have hnil : ps' = [] := by simpa using hlen
            subst hnil
            simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hbound hid hdef
            exact checkLeaf_sound hokHead hE_mem hdef (hlt_q p (by simp)) hbound hid
          | succ k' =>
            have hps'_in : ∀ x ∈ ps', x ∈ rest := by
              intro x hx
              have hmem := hin x (by simp [hx])
              simp only [List.mem_cons] at hmem
              rcases hmem with rfl | hmem
              · exact absurd (hp_pw.1 x hx) (lt_irrefl _)
              · exact hmem
            have hbound' : (A * p) * ps'.prod * q < 10 ^ 21 := by
              simp only [List.prod_cons] at hbound
              linarith only [hbound, show A * (p * ps'.prod) * q = (A * p) * ps'.prod * q by ring]
            have hid' : 2 * ((A * p) * ps'.prod * q) + E =
                (S * (p + 1)) * (ps'.map (· + 1)).prod * (q + 1) := by
              simp only [List.prod_cons, List.map_cons] at hid
              linarith only [hid,
                show A * (p * ps'.prod) * q = (A * p) * ps'.prod * q by ring,
                show S * ((p + 1) * (ps'.map (· + 1)).prod) * (q + 1) =
                  (S * (p + 1)) * (ps'.map (· + 1)).prod * (q + 1) by ring]
            have hdef' : (S * (p + 1)) * (ps'.map (· + 1)).prod < 2 * ((A * p) * ps'.prod) := by
              simp only [List.prod_cons, List.map_cons] at hdef
              linarith only [hdef,
                show S * ((p + 1) * (ps'.map (· + 1)).prod) = (S * (p + 1)) * (ps'.map (· + 1)).prod by ring,
                show 2 * (A * (p * ps'.prod)) = 2 * ((A * p) * ps'.prod) by ring]
            exact checkRec_sound rest hsorted.2 hrest_pos k' (A * p) (S * (p + 1)) ps' q E Es
              (Nat.mul_pos hA_pos hp_pos) hE_pos hokHead (by simp only [List.length_cons] at hlen; omega) hp_pw.2
              hps'_in (fun x hx => hlt_q x (by simp [hx])) hE_mem hbound' hid' hdef'
        · have hall_rest : ∀ x ∈ p1 :: ps', x ∈ rest := by
            intro x hx
            have hmem := hin x hx
            simp only [List.mem_cons] at hmem hx
            rcases hmem with rfl | hmem
            · rcases hx with rfl | hx
              · exact absurd rfl heq
              · have := hp_pw.1 x hx
                omega
            · exact hmem
          exact checkRec_sound rest hsorted.2 hrest_pos k A S (p1 :: ps') q E Es
            hA_pos hE_pos hokRest hlen (List.pairwise_cons.mpr hp_pw) hall_rest hlt_q
            hE_mem hbound hid hdef

private theorem check_e4_ok :
    checkRec 4 146916525 290220512 good1List [2, 14] = true := by decide +kernel

private theorem check_e2_all1_ok :
    checkRec 4 277725 548576 good1List [14] = true := by decide +kernel

private theorem check_e2_onesq_ok :
    good2List.all (fun q =>
      checkRec 3 (277725 * q * q) (548576 * (1 + q + q * q)) good1List [14]) = true := by
  decide +kernel

private lemma mod_filter_one {n p E : ℕ} (hp : p.Prime) (hgt : 265 ≤ p)
    (hdvd_sig : p + 1 ∣ sigma 1 n) (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h23n : 23 ∣ n)
    (hid : 2 * n + E = sigma 1 n) (hE : E = 2 ∨ E = 14) :
    p % 3 = 1 ∧ p % 5 ≠ 4 ∧ p % 23 ≠ 22 := by
  have hdvdE : ∀ d, d ∣ n → d ∣ p + 1 → d ∣ E := by
    intro d hdn hdp
    have hds : d ∣ sigma 1 n := dvd_trans hdp hdvd_sig
    have h1 : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
    exact (Nat.dvd_add_right h1).mp (hid.symm ▸ hds)
  have h3not : ¬ 3 ∣ p + 1 := fun h => by
    have := hdvdE 3 h3n h
    rcases hE with rfl | rfl <;> omega
  have h5not : ¬ 5 ∣ p + 1 := fun h => by
    have := hdvdE 5 h5n h
    rcases hE with rfl | rfl <;> omega
  have h23not : ¬ 23 ∣ p + 1 := fun h => by
    have := hdvdE 23 h23n h
    rcases hE with rfl | rfl <;> omega
  have h3ne0 : p % 3 ≠ 0 := fun h => by
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3p
    omega
  refine ⟨?_, ?_, ?_⟩ <;> omega

private lemma mod_filter_two {n p E : ℕ} (hp : p.Prime) (hgt : 265 ≤ p)
    (hdvd_sig : 1 + p + p ^ 2 ∣ sigma 1 n) (h3n : 3 ∣ n)
    (hid : 2 * n + E = sigma 1 n) (hE : E = 14) :
    p % 3 = 2 := by
  have h3not : ¬ 3 ∣ 1 + p + p ^ 2 := fun h => by
    have hds : 3 ∣ sigma 1 n := dvd_trans h hdvd_sig
    have h1 : 3 ∣ 2 * n := dvd_mul_of_dvd_right h3n 2
    have h3E : 3 ∣ E := (Nat.dvd_add_right h1).mp (hid.symm ▸ hds)
    rw [hE] at h3E
    omega
  have h3ne0 : p % 3 ≠ 0 := fun h => by
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3p
    omega
  have hmod : (1 + p + p ^ 2) % 3 ≠ 0 := fun h => h3not (Nat.dvd_of_mod_eq_zero h)
  have hr : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hr with h1 | h2
  · exfalso
    have : (1 + p + p ^ 2) % 3 = 0 := by
      have : p = 3 * (p / 3) + 1 := by omega
      rw [this]; ring_nf; omega
    exact hmod this
  · exact h2

private lemma close_e2_onesq_core {q r1 r2 r3 r4 : ℕ}
    (hq : q.Prime) (hr1 : r1.Prime) (hr2 : r2.Prime) (hr3 : r3.Prime) (hr4 : r4.Prime)
    (hq_lo : 265 ≤ q) (hr1_lo : 265 ≤ r1)
    (hr12 : r1 < r2) (hr23 : r2 < r3) (hr34 : r3 < r4)
    (hq_m3 : q % 3 = 2)
    (hr1_m : r1 % 3 = 1 ∧ r1 % 5 ≠ 4 ∧ r1 % 23 ≠ 22)
    (hr2_m : r2 % 3 = 1 ∧ r2 % 5 ≠ 4 ∧ r2 % 23 ≠ 22)
    (hr3_m : r3 % 3 = 1 ∧ r3 % 5 ≠ 4 ∧ r3 % 23 ≠ 22)
    (hr4_m : r4 % 3 = 1 ∧ r4 % 5 ≠ 4 ∧ r4 % 23 ≠ 22)
    (hbound : 277725 * q ^ 2 * r1 * r2 * r3 * r4 < 10 ^ 21)
    (hid : 2 * (277725 * q ^ 2 * r1 * r2 * r3 * r4) + 14 =
      548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1))
    (hdef : 548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) <
      2 * (277725 * q ^ 2 * r1 * r2 * r3)) : False := by
  have hq_ge : 269 ≤ q := good2_ge_269 hq hq_lo hq_m3
  have hr1_ge : 271 ≤ r1 := good1_ge_271 hr1 hr1_lo hr1_m.1 hr1_m.2.1 hr1_m.2.2
  have hr2_ge : 277 ≤ r2 := good1_next_277 hr2 (by omega) hr2_m.1 hr2_m.2.1 hr2_m.2.2
  have hr3_ge : 283 ≤ r3 := good1_next_283 hr3 (by omega) hr3_m.1 hr3_m.2.1 hr3_m.2.2
  have hr4_ge : 307 ≤ r4 := good1_next_307 hr4 (by omega) hr4_m.1 hr4_m.2.1 hr4_m.2.2
  have hq_lt : q < 744 := by
    by_contra! hge
    have h1 : 277725 * 744 ^ 2 * 271 * 277 * 283 * 307 ≤ 277725 * q ^ 2 * r1 * r2 * r3 * r4 := by
      have hsq : 744 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hge 2
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 277725 hsq) hr1_ge) hr2_ge) hr3_ge) hr4_ge
    have h2 : 10 ^ 21 ≤ 277725 * 744 ^ 2 * 271 * 277 * 283 * 307 := by decide +kernel
    omega
  have hr3_lt : r3 < 1387 := by
    by_contra! hge
    have hq_r : (1 + q + q ^ 2) * 268 ≤ 269 * q ^ 2 := by nlinarith
    have hr1_r : (r1 + 1) * 271 ≤ 272 * r1 := by nlinarith
    have hr2_r : (r2 + 1) * 277 ≤ 278 * r2 := by nlinarith
    have hr3_r : (r3 + 1) * 1387 ≤ 1388 * r3 := by nlinarith
    have hr4_r : (r4 + 1) * 1387 ≤ 1388 * r4 := by nlinarith
    have hprod_le :
        ((1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1)) *
          (268 * 271 * 277 * 1387 ^ 2) ≤
        (269 * 272 * 278 * 1388 ^ 2) * (q ^ 2 * r1 * r2 * r3 * r4) := by
      have h12 := Nat.mul_le_mul hq_r hr1_r
      have h123 := Nat.mul_le_mul h12 hr2_r
      have h1234 := Nat.mul_le_mul h123 hr3_r
      have h12345 := Nat.mul_le_mul h1234 hr4_r
      linarith only [h12345,
        show ((1 + q + q ^ 2) * 268 * ((r1 + 1) * 271) * ((r2 + 1) * 277) *
            ((r3 + 1) * 1387) * ((r4 + 1) * 1387)) =
          ((1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1)) *
            (268 * 271 * 277 * 1387 ^ 2) by ring,
        show (269 * q ^ 2 * (272 * r1) * (278 * r2) * (1388 * r3) * (1388 * r4)) =
          (269 * 272 * 278 * 1388 ^ 2) * (q ^ 2 * r1 * r2 * r3 * r4) by ring]
    have hconst : 548576 * (269 * 272 * 278 * 1388 ^ 2) ≤
        2 * 277725 * (268 * 271 * 277 * 1387 ^ 2) := by decide +kernel
    have hlt_sig : 2 * (277725 * q ^ 2 * r1 * r2 * r3 * r4) <
        548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) := by omega
    have hmul_lt := Nat.mul_lt_mul_of_pos_right hlt_sig (by decide : 0 < 268 * 271 * 277 * 1387 ^ 2)
    have hstep1 := Nat.mul_le_mul_left 548576 hprod_le
    have hstep2 := Nat.mul_le_mul_right (q ^ 2 * r1 * r2 * r3 * r4) hconst
    linarith only [hmul_lt, hstep1, hstep2,
      show 548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) *
          (268 * 271 * 277 * 1387 ^ 2) =
        548576 * (((1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1)) *
          (268 * 271 * 277 * 1387 ^ 2)) by ring,
      show 548576 * ((269 * 272 * 278 * 1388 ^ 2) * (q ^ 2 * r1 * r2 * r3 * r4)) =
        548576 * (269 * 272 * 278 * 1388 ^ 2) * (q ^ 2 * r1 * r2 * r3 * r4) by ring,
      show 2 * 277725 * (268 * 271 * 277 * 1387 ^ 2) * (q ^ 2 * r1 * r2 * r3 * r4) =
        2 * (277725 * q ^ 2 * r1 * r2 * r3 * r4) * (268 * 271 * 277 * 1387 ^ 2) by ring]
  have hq_mem : q ∈ good2List := mem_good2List hq hq_lo hq_lt hq_m3
  have hr1_mem : r1 ∈ good1List := mem_good1List hr1 hr1_lo (by omega) hr1_m.1 hr1_m.2.1 hr1_m.2.2
  have hr2_mem : r2 ∈ good1List := mem_good1List hr2 (by omega) (by omega) hr2_m.1 hr2_m.2.1 hr2_m.2.2
  have hr3_mem : r3 ∈ good1List := mem_good1List hr3 (by omega) hr3_lt hr3_m.1 hr3_m.2.1 hr3_m.2.2
  have hchk := List.all_eq_true.mp check_e2_onesq_ok q hq_mem
  have hA_pos : 0 < 277725 * q * q := by positivity
  have hbound' : (277725 * q * q) * [r1, r2, r3].prod * r4 < 10 ^ 21 := by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    linarith only [hbound, show 277725 * q * q * (r1 * (r2 * r3)) * r4 =
      277725 * q ^ 2 * r1 * r2 * r3 * r4 by ring]
  have hid' : 2 * ((277725 * q * q) * [r1, r2, r3].prod * r4) + 14 =
      (548576 * (1 + q + q * q)) * ([r1, r2, r3].map (· + 1)).prod * (r4 + 1) := by
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    linarith only [hid,
      show 277725 * q * q * (r1 * (r2 * r3)) * r4 = 277725 * q ^ 2 * r1 * r2 * r3 * r4 by ring,
      show 548576 * (1 + q + q * q) * ((r1 + 1) * ((r2 + 1) * (r3 + 1))) * (r4 + 1) =
        548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1) by ring]
  have hdef' : (548576 * (1 + q + q * q)) * ([r1, r2, r3].map (· + 1)).prod <
      2 * ((277725 * q * q) * [r1, r2, r3].prod) := by
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    linarith only [hdef,
      show 548576 * (1 + q + q * q) * ((r1 + 1) * ((r2 + 1) * (r3 + 1))) =
        548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) by ring,
      show 2 * (277725 * q * q * (r1 * (r2 * r3))) =
        2 * (277725 * q ^ 2 * r1 * r2 * r3) by ring]
  exact checkRec_sound good1List (isStrictSorted_pairwise _ good1List_sorted)
    (fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp good1List_pos x hx))
    2 (277725 * q * q) (548576 * (1 + q + q * q)) [r1, r2, r3] r4 14 [14]
    hA_pos (by decide) hchk rfl
    (by simp [hr12, hr23, lt_trans hr12 hr23])
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> omega)
    (by simp) hbound' hid' hdef'

private lemma close_all1_core {M S p1 p2 p3 p4 p5 E : ℕ} {Es : List ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_lo : 265 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hp4_lt : p4 < 1387)
    (hm1 : p1 % 3 = 1 ∧ p1 % 5 ≠ 4 ∧ p1 % 23 ≠ 22)
    (hm2 : p2 % 3 = 1 ∧ p2 % 5 ≠ 4 ∧ p2 % 23 ≠ 22)
    (hm3 : p3 % 3 = 1 ∧ p3 % 5 ≠ 4 ∧ p3 % 23 ≠ 22)
    (hm4 : p4 % 3 = 1 ∧ p4 % 5 ≠ 4 ∧ p4 % 23 ≠ 22)
    (hM_pos : 0 < M) (hE_pos : 0 < E) (hE_mem : E ∈ Es)
    (hchk : checkRec 4 M S good1List Es = true)
    (hbound : M * p1 * p2 * p3 * p4 * p5 < 10 ^ 21)
    (hid : 2 * (M * p1 * p2 * p3 * p4 * p5) + E =
      S * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hdef : S * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) <
      2 * (M * p1 * p2 * p3 * p4)) : False := by
  have h1m : p1 ∈ good1List := mem_good1List hp1 hp1_lo (by omega) hm1.1 hm1.2.1 hm1.2.2
  have h2m : p2 ∈ good1List := mem_good1List hp2 (by omega) (by omega) hm2.1 hm2.2.1 hm2.2.2
  have h3m : p3 ∈ good1List := mem_good1List hp3 (by omega) (by omega) hm3.1 hm3.2.1 hm3.2.2
  have h4m : p4 ∈ good1List := mem_good1List hp4 (by omega) hp4_lt hm4.1 hm4.2.1 hm4.2.2
  have hbound' : M * [p1, p2, p3, p4].prod * p5 < 10 ^ 21 := by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    linarith only [hbound, show M * (p1 * (p2 * (p3 * p4))) * p5 = M * p1 * p2 * p3 * p4 * p5 by ring]
  have hid' : 2 * (M * [p1, p2, p3, p4].prod * p5) + E =
      S * ([p1, p2, p3, p4].map (· + 1)).prod * (p5 + 1) := by
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    linarith only [hid,
      show M * (p1 * (p2 * (p3 * p4))) * p5 = M * p1 * p2 * p3 * p4 * p5 by ring,
      show S * ((p1 + 1) * ((p2 + 1) * ((p3 + 1) * (p4 + 1)))) * (p5 + 1) =
        S * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) by ring]
  have hdef' : S * ([p1, p2, p3, p4].map (· + 1)).prod < 2 * (M * [p1, p2, p3, p4].prod) := by
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil]
    linarith only [hdef,
      show S * ((p1 + 1) * ((p2 + 1) * ((p3 + 1) * (p4 + 1)))) =
        S * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) by ring,
      show 2 * (M * (p1 * (p2 * (p3 * p4)))) = 2 * (M * p1 * p2 * p3 * p4) by ring]
  exact checkRec_sound good1List (isStrictSorted_pairwise _ good1List_sorted)
    (fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp good1List_pos x hx))
    3 M S [p1, p2, p3, p4] p5 E Es hM_pos hE_pos hchk rfl
    (by simp [h12, h23, h34, lt_trans h12 h23, lt_trans h23 h34, lt_trans (lt_trans h12 h23) h34])
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> omega)
    hE_mem hbound' hid' hdef'

private lemma not_dvd_525 {p : ℕ} (hp : p.Prime) (hgt : 7 < p) : ¬ p ∣ 525 := by
  intro hd
  have h525 : (525 : ℕ) = 3 * 5 ^ 2 * 7 := by decide
  rw [h525] at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with (h3 | h5) | h7
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h5); omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7; omega

private lemma not_dvd_prime_pow_of_lt {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : q < p) :
    ¬ p ∣ q ^ a := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  omega

private lemma sigma_one_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma sigma_one_pow1 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 1) = p + 1 := by
  rw [pow_one, sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]; ring

private lemma sigma_525 : sigma 1 525 = 992 := by
  have h525 : (525 : ℕ) = 3 ^ 1 * 5 ^ 2 * 7 ^ 1 := by norm_num
  rw [h525, sigma_mul (by decide), sigma_mul (by decide),
    sigma_one_pow1 (by norm_num), sigma_one_sq (by norm_num), sigma_one_pow1 (by norm_num)]
  norm_num

private lemma sigma_23_1 : sigma 1 (23 ^ 1) = 24 := by
  rw [sigma_one_pow1 (by norm_num)]

private lemma sigma_23_2 : sigma 1 (23 ^ 2) = 553 := by
  rw [sigma_one_sq (by norm_num)]
  norm_num

private lemma sigma_23_3 : sigma 1 (23 ^ 3) = 12720 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, sigma_prime_pow_succ (by norm_num), sigma_23_2]

private lemma sigma_23_4 : sigma 1 (23 ^ 4) = 292561 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, sigma_prime_pow_succ (by norm_num), sigma_23_3]

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa using sigma_one_pow1 hp

private lemma mul_sub_one_le {a b : ℕ} (h : a ≤ b) : b * (a - 1) ≤ a * (b - 1) := by
  rcases a with _ | a'
  · simp
  · rcases b with _ | b'
    · omega
    · simp only [Nat.add_sub_cancel]
      have h1 : (b' + 1) * a' = a' * b' + a' := by ring
      have h2 : (a' + 1) * b' = a' * b' + b' := by ring
      omega

private lemma ratio_step {p c : ℕ} (h : c ≤ p) : (p + 1) * c ≤ (c + 1) * p := by
  calc (p + 1) * c = p * c + c := by ring
    _ ≤ p * c + p := Nat.add_le_add_left h _
    _ = (c + 1) * p := by ring

private lemma sigma_ratio_bound {n s p1 p2 p3 p4 p5 c k : ℕ}
    (hsig_ub : s * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * 525 <
      992 * 23 * p1 * p2 * p3 * p4 * p5 * n)
    (h1 : c ≤ p1) (h2 : c ≤ p2) (h3 : c ≤ p3) (h4 : c ≤ p4) (h5 : c ≤ p5)
    (hc : 2 ≤ c)
    (hconst : 992 * 23 * c ^ 5 ≤ k * 525 * 22 * (c - 1) ^ 5) :
    s < k * n := by
  have hr1 := mul_sub_one_le h1
  have hr2 := mul_sub_one_le h2
  have hr3 := mul_sub_one_le h3
  have hr4 := mul_sub_one_le h4
  have hr5 := mul_sub_one_le h5
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hr1 hr2) hr3) hr4) hr5
  have h5' : p1 * p2 * p3 * p4 * p5 * (c - 1) ^ 5 ≤
      c ^ 5 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) := by
    linarith only [hm,
      show p1 * (c - 1) * (p2 * (c - 1)) * (p3 * (c - 1)) * (p4 * (c - 1)) * (p5 * (c - 1)) =
        p1 * p2 * p3 * p4 * p5 * (c - 1) ^ 5 by ring,
      show c * (p1 - 1) * (c * (p2 - 1)) * (c * (p3 - 1)) * (c * (p4 - 1)) * (c * (p5 - 1)) =
        c ^ 5 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) by ring]
  have hc1_pos : 0 < (c - 1) ^ 5 := pow_pos (by omega) 5
  have hmul1 := Nat.mul_lt_mul_of_pos_right hsig_ub hc1_pos
  have hmul2 : 992 * 23 * p1 * p2 * p3 * p4 * p5 * n * (c - 1) ^ 5 ≤
      k * n * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * 525 * (c - 1) ^ 5 := by
    have ha := Nat.mul_le_mul_left (992 * 23 * n) h5'
    have hb := Nat.mul_le_mul_right ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * n) hconst
    linarith only [ha, hb,
      show 992 * 23 * n * (p1 * p2 * p3 * p4 * p5 * (c - 1) ^ 5) =
        992 * 23 * p1 * p2 * p3 * p4 * p5 * n * (c - 1) ^ 5 by ring,
      show 992 * 23 * n * (c ^ 5 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1))) =
        992 * 23 * c ^ 5 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * n) by ring,
      show k * 525 * 22 * (c - 1) ^ 5 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * n) =
        k * n * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * 525 * (c - 1) ^ 5 by ring]
  have hlt_mul : s * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * 525 * (c - 1) ^ 5) <
      (k * n) * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * 525 * (c - 1) ^ 5) := by
    linarith only [hmul1, hmul2,
      show s * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * 525 * (c - 1) ^ 5 =
        s * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * 525 * (c - 1) ^ 5) by ring,
      show k * n * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * 525 * (c - 1) ^ 5 =
        (k * n) * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * 525 * (c - 1) ^ 5) by ring]
  exact Nat.lt_of_mul_lt_mul_right hlt_mul

private lemma mul_lt_mul_nat {a b c d : ℕ} (h1 : a < b) (h2 : c < d) : a * c < b * d :=
  Nat.mul_lt_mul_of_lt_of_le h1 (le_of_lt h2) (by omega)

private lemma not_dvd_prime_pow_of_ne {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ a := by
  intro hd
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd))

private lemma not_dvd_277725 {p : ℕ} (hp : p.Prime) (hgt : 23 < p) : ¬ p ∣ 525 * 23 ^ 2 := fun h =>
  (hp.dvd_mul.mp h).elim (not_dvd_525 hp (by omega)) (not_dvd_prime_pow_of_lt hp (by norm_num) hgt)

private lemma close_e2_all1 {n p1 p2 p3 p4 p5 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp1_ge : 265 ≤ p1) (hp2_ge : p1 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3)
    (hp4_ge : p3 + 2 ≤ p4) (hp5_ge : p4 + 2 ≤ p5)
    (hcop23 : Nat.Coprime 525 (23 ^ 2))
    (hcop1 : Nat.Coprime (525 * 23 ^ 2) (p1 ^ 1))
    (hcop2 : Nat.Coprime (525 * 23 ^ 2 * p1 ^ 1) (p2 ^ 1))
    (hcop3 : Nat.Coprime (525 * 23 ^ 2 * p1 ^ 1 * p2 ^ 1) (p3 ^ 1))
    (hcop4 : Nat.Coprime (525 * 23 ^ 2 * p1 ^ 1 * p2 ^ 1 * p3 ^ 1) (p4 ^ 1))
    (hn_M2 : n = 277725 * p1 * p2 * p3 * p4 * p5)
    (hs_M2 : sigma 1 n = 548576 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1))
    (hbound : n < 10 ^ 21) (hab : 2 * n < sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_id : 2 * n + 14 = sigma 1 n)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h23n : 23 ∣ n) : False := by
  have hEc : (14 : ℕ) = 2 ∨ (14 : ℕ) = 14 := Or.inr rfl
  have hm1 := mod_filter_one hp1 hp1_ge (hs_M2.symm ▸ ⟨548576 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩)
    h3n h5n h23n hE_id hEc
  have hm2 := mod_filter_one hp2 (by omega) (hs_M2.symm ▸ ⟨548576 * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩)
    h3n h5n h23n hE_id hEc
  have hm3 := mod_filter_one hp3 (by omega) (hs_M2.symm ▸ ⟨548576 * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩)
    h3n h5n h23n hE_id hEc
  have hm4 := mod_filter_one hp4 (by omega) (hs_M2.symm ▸ ⟨548576 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩)
    h3n h5n h23n hE_id hEc
  have hp1_g : 271 ≤ p1 := good1_ge_271 hp1 hp1_ge hm1.1 hm1.2.1 hm1.2.2
  have hp2_g : 277 ≤ p2 := good1_next_277 hp2 (by omega) hm2.1 hm2.2.1 hm2.2.2
  have hp3_g : 283 ≤ p3 := good1_next_283 hp3 (by omega) hm3.1 hm3.2.1 hm3.2.2
  have hp4_lt : p4 < 1387 := by
    by_contra! hge
    have hr1 : (p1 + 1) * 271 ≤ 272 * p1 := ratio_step hp1_g
    have hr2 : (p2 + 1) * 277 ≤ 278 * p2 := ratio_step hp2_g
    have hr3 : (p3 + 1) * 283 ≤ 284 * p3 := ratio_step hp3_g
    have hr4 : (p4 + 1) * 1221 ≤ 1222 * p4 := ratio_step (by omega)
    have hr5 : (p5 + 1) * 1221 ≤ 1222 * p5 := ratio_step (by omega)
    have hpr := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hr1 hr2) hr3) hr4) hr5
    have hpr' : (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (271 * 277 * 283 * 1221 ^ 2) ≤
        (272 * 278 * 284 * 1222 ^ 2) * (p1 * p2 * p3 * p4 * p5) := by
      linarith only [hpr,
        show (p1 + 1) * 271 * ((p2 + 1) * 277) * ((p3 + 1) * 283) *
            ((p4 + 1) * 1221) * ((p5 + 1) * 1221) =
          (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (271 * 277 * 283 * 1221 ^ 2) by ring,
        show 272 * p1 * (278 * p2) * (284 * p3) * (1222 * p4) * (1222 * p5) =
          (272 * 278 * 284 * 1222 ^ 2) * (p1 * p2 * p3 * p4 * p5) by ring]
    have hconst : 548576 * (272 * 278 * 284 * 1222 ^ 2) ≤
        2 * 277725 * (271 * 277 * 283 * 1221 ^ 2) := by decide +kernel
    have hmul_lt := Nat.mul_lt_mul_of_pos_right hab (by decide : 0 < 271 * 277 * 283 * 1221 ^ 2)
    rw [hs_M2, hn_M2] at hmul_lt
    have hstep1 := Nat.mul_le_mul_left 548576 hpr'
    have hstep2 := Nat.mul_le_mul_right (p1 * p2 * p3 * p4 * p5) hconst
    linarith only [hmul_lt, hstep1, hstep2,
      show 548576 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (271 * 277 * 283 * 1221 ^ 2) =
        548576 * ((p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (271 * 277 * 283 * 1221 ^ 2)) by ring,
      show 548576 * ((272 * 278 * 284 * 1222 ^ 2) * (p1 * p2 * p3 * p4 * p5)) =
        548576 * (272 * 278 * 284 * 1222 ^ 2) * (p1 * p2 * p3 * p4 * p5) by ring,
      show 2 * 277725 * (271 * 277 * 283 * 1221 ^ 2) * (p1 * p2 * p3 * p4 * p5) =
        2 * (277725 * p1 * p2 * p3 * p4 * p5) * (271 * 277 * 283 * 1221 ^ 2) by ring]
  have hdef4 : 548576 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) <
      2 * (277725 * p1 * p2 * p3 * p4) := by
    have hlt : 277725 * p1 * p2 * p3 * p4 < n := by
      rw [hn_M2]
      have h1 := Nat.mul_lt_mul_of_pos_left (by omega : 1 < p5) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos (by decide : 0 < 277725) hp1.pos) hp2.pos) hp3.pos) hp4.pos)
      simpa using h1
    have hsd := sigma_lt_two_of_proper_dvd hprim ⟨p5, hn_M2⟩ hlt
    have hsig4 : sigma 1 (277725 * p1 * p2 * p3 * p4) =
        548576 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      have h1 : (277725 : ℕ) = 525 * 23 ^ 2 := by decide
      rw [h1]
      have c4 : Nat.Coprime (525 * 23 ^ 2 * p1 * p2 * p3) p4 := by simpa using hcop4
      have c3 : Nat.Coprime (525 * 23 ^ 2 * p1 * p2) p3 := by simpa using hcop3
      have c2 : Nat.Coprime (525 * 23 ^ 2 * p1) p2 := by simpa using hcop2
      have c1 : Nat.Coprime (525 * 23 ^ 2) p1 := by simpa using hcop1
      rw [sigma_mul c4, sigma_mul c3, sigma_mul c2, sigma_mul c1, sigma_mul hcop23,
        sigma_525, sigma_23_2, sigma_one_prime hp1, sigma_one_prime hp2,
        sigma_one_prime hp3, sigma_one_prime hp4]
    omega
  exact close_all1_core hp1 hp2 hp3 hp4 hp1_ge (by omega) (by omega) (by omega) (by omega)
    hp4_lt hm1 hm2 hm3 hm4 (by decide : 0 < 277725) (by decide : 0 < 14) (by simp : (14 : ℕ) ∈ [14])
    check_e2_all1_ok (hn_M2 ▸ hbound) (by rw [← hn_M2, ← hs_M2]; exact hE_id) hdef4

private lemma close_e2_onesq_wrap {n q r1 r2 r3 r4 : ℕ}
    (hq : q.Prime) (hr1 : r1.Prime) (hr2 : r2.Prime) (hr3 : r3.Prime) (hr4 : r4.Prime)
    (hq_lo : 265 ≤ q) (hr1_lo : 265 ≤ r1)
    (hr12 : r1 < r2) (hr23 : r2 < r3) (hr34 : r3 < r4)
    (hq_ne1 : q ≠ r1) (hq_ne2 : q ≠ r2) (hq_ne3 : q ≠ r3)
    (hn : n = 277725 * q ^ 2 * r1 * r2 * r3 * r4)
    (hs : sigma 1 n = 548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1))
    (hbound : n < 10 ^ 21) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_id : 2 * n + 14 = sigma 1 n) (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h23n : 23 ∣ n) : False := by
  have hEc : (14 : ℕ) = 2 ∨ (14 : ℕ) = 14 := Or.inr rfl
  have hq_m := mod_filter_two hq hq_lo
    (hs.symm ▸ ⟨548576 * (r1 + 1) * (r2 + 1) * (r3 + 1) * (r4 + 1), by ring⟩) h3n hE_id rfl
  have hm1 := mod_filter_one hr1 hr1_lo
    (hs.symm ▸ ⟨548576 * (1 + q + q ^ 2) * (r2 + 1) * (r3 + 1) * (r4 + 1), by ring⟩) h3n h5n h23n hE_id hEc
  have hm2 := mod_filter_one hr2 (by omega)
    (hs.symm ▸ ⟨548576 * (1 + q + q ^ 2) * (r1 + 1) * (r3 + 1) * (r4 + 1), by ring⟩) h3n h5n h23n hE_id hEc
  have hm3 := mod_filter_one hr3 (by omega)
    (hs.symm ▸ ⟨548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r4 + 1), by ring⟩) h3n h5n h23n hE_id hEc
  have hm4 := mod_filter_one hr4 (by omega)
    (hs.symm ▸ ⟨548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1), by ring⟩) h3n h5n h23n hE_id hEc
  have hdef4 : 548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) <
      2 * (277725 * q ^ 2 * r1 * r2 * r3) := by
    have hlt : 277725 * q ^ 2 * r1 * r2 * r3 < n := by
      rw [hn]
      have h1 := Nat.mul_lt_mul_of_pos_left (by omega : 1 < r4) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos (by decide : 0 < 277725) (pow_pos hq.pos 2)) hr1.pos) hr2.pos) hr3.pos)
      simpa using h1
    have hsd := sigma_lt_two_of_proper_dvd hprim ⟨r4, hn⟩ hlt
    have hsig4 : sigma 1 (277725 * q ^ 2 * r1 * r2 * r3) =
        548576 * (1 + q + q ^ 2) * (r1 + 1) * (r2 + 1) * (r3 + 1) := by
      have h1 : (277725 : ℕ) = 525 * 23 ^ 2 := by decide
      rw [h1]
      have cq : Nat.Coprime (525 * 23 ^ 2) (q ^ 2) :=
        (hq.coprime_iff_not_dvd.mpr (not_dvd_277725 hq (by omega))).symm.pow_right 2
      have cr1 : Nat.Coprime (525 * 23 ^ 2 * q ^ 2) r1 :=
        (hr1.coprime_iff_not_dvd.mpr fun h => (hr1.dvd_mul.mp h).elim
          (not_dvd_277725 hr1 (by omega)) (not_dvd_prime_pow_of_ne hr1 hq hq_ne1.symm)).symm
      have cr2 : Nat.Coprime (525 * 23 ^ 2 * q ^ 2 * r1) r2 :=
        (hr2.coprime_iff_not_dvd.mpr fun h => (hr2.dvd_mul.mp h).elim
          (fun h' => (hr2.dvd_mul.mp h').elim (not_dvd_277725 hr2 (by omega))
            (not_dvd_prime_pow_of_ne hr2 hq hq_ne2.symm))
          (fun h' => (by omega : r2 ≠ r1) ((Nat.prime_dvd_prime_iff_eq hr2 hr1).mp h'))).symm
      have cr3 : Nat.Coprime (525 * 23 ^ 2 * q ^ 2 * r1 * r2) r3 :=
        (hr3.coprime_iff_not_dvd.mpr fun h => (hr3.dvd_mul.mp h).elim
          (fun h' => (hr3.dvd_mul.mp h').elim
            (fun h'' => (hr3.dvd_mul.mp h'').elim (not_dvd_277725 hr3 (by omega))
              (not_dvd_prime_pow_of_ne hr3 hq hq_ne3.symm))
            (fun h'' => (by omega : r3 ≠ r1) ((Nat.prime_dvd_prime_iff_eq hr3 hr1).mp h'')))
          (fun h' => (by omega : r3 ≠ r2) ((Nat.prime_dvd_prime_iff_eq hr3 hr2).mp h'))).symm
      rw [sigma_mul cr3, sigma_mul cr2, sigma_mul cr1, sigma_mul cq,
        sigma_mul (by decide : Nat.Coprime 525 (23 ^ 2)),
        sigma_525, sigma_23_2, sigma_one_sq hq,
        sigma_one_prime hr1, sigma_one_prime hr2, sigma_one_prime hr3]
    omega
  exact close_e2_onesq_core hq hr1 hr2 hr3 hr4 hq_lo hr1_lo hr12 hr23 hr34
    hq_m hm1 hm2 hm3 hm4 (hn ▸ hbound) (by rw [← hn, ← hs]; exact hE_id) hdef4

private lemma close_e2_branch {n p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 E : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp1_ge : 265 ≤ p1) (hp2_ge : p1 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3)
    (hp4_ge : p3 + 2 ≤ p4) (hp5_ge : p4 + 2 ≤ p5)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) (ha5 : 0 < a5)
    (hcop23 : Nat.Coprime 525 (23 ^ 2))
    (hcop1 : Nat.Coprime (525 * 23 ^ 2) (p1 ^ a1))
    (hcop2 : Nat.Coprime (525 * 23 ^ 2 * p1 ^ a1) (p2 ^ a2))
    (hcop3 : Nat.Coprime (525 * 23 ^ 2 * p1 ^ a1 * p2 ^ a2) (p3 ^ a3))
    (hcop4 : Nat.Coprime (525 * 23 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (p4 ^ a4))
    (hn_eq : n = 525 * 23 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_n : sigma 1 n = 992 * sigma 1 (23 ^ 2) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
      sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5))
    (hbound : n < 10 ^ 21) (hab : 2 * n < sigma 1 n)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_id : 2 * n + E = sigma 1 n) (hE_cases : E = 2 ∨ E = 14)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h7n : 7 ∣ n) (h23n : 23 ∣ n) : False := by
  have h7s : 7 ∣ sigma 1 n := by
    rw [hsig_n, sigma_23_2]
    exact ⟨992 * 79 * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
      sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5), by ring⟩
  have h7E : 7 ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right h7n 2)).mp (hE_id.symm ▸ h7s)
  have hE14 : E = 14 := by rcases hE_cases with h | h <;> omega
  subst hE14
  have ha_sum_le : a1 + a2 + a3 + a4 + a5 ≤ 6 := by
    by_contra! hgt
    have hpow_ge : 265 ^ (a1 + a2 + a3 + a4 + a5) ≤
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      have h1 : 265 ^ a1 ≤ p1 ^ a1 := Nat.pow_le_pow_left hp1_ge a1
      have h2 : 265 ^ a2 ≤ p2 ^ a2 := Nat.pow_le_pow_left (by omega) a2
      have h3 : 265 ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left (by omega) a3
      have h4 : 265 ^ a4 ≤ p4 ^ a4 := Nat.pow_le_pow_left (by omega) a4
      have h5 : 265 ^ a5 ≤ p5 ^ a5 := Nat.pow_le_pow_left (by omega) a5
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add] at hm
      exact hm
    have h7 : 265 ^ 7 ≤ 265 ^ (a1 + a2 + a3 + a4 + a5) := Nat.pow_le_pow_right (by decide) (by omega)
    have hn_ge : 277725 * 265 ^ 7 ≤ n := by
      rw [hn_eq]
      have h1 : 277725 = 525 * 23 ^ 2 := by decide
      have h2 := Nat.mul_le_mul_left 277725 (le_trans h7 hpow_ge)
      linarith only [h2, h1,
        show 525 * 23 ^ 2 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 =
          277725 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) by rw [h1]; ring]
    have hbig : 10 ^ 21 ≤ 277725 * 265 ^ 7 := by decide +kernel
    exact not_lt_of_ge (le_trans hbig hn_ge) hbound
  have hn_M2 : n = 277725 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    rw [hn_eq]; ring
  have hs_M2 : sigma 1 n = 548576 * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
      sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
    rw [hsig_n, sigma_23_2]
  have hcase_a : (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) ∨
      (a1 = 2 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) ∨
      (a1 = 1 ∧ a2 = 2 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 2 ∧ a4 = 1 ∧ a5 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 2 ∧ a5 = 1) ∨
      (a1 = 1 ∧ a2 = 1 ∧ a3 = 1 ∧ a4 = 1 ∧ a5 = 2) := by omega
  rcases hcase_a with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact close_e2_all1 hp1 hp2 hp3 hp4 hp1_ge hp2_ge hp3_ge hp4_ge hp5_ge
      hcop23 hcop1 hcop2 hcop3 hcop4
      (by rw [hn_M2]; ring)
      (by rw [hs_M2, sigma_one_pow1 hp1, sigma_one_pow1 hp2, sigma_one_pow1 hp3,
        sigma_one_pow1 hp4, sigma_one_pow1 hp5])
      hbound hab hprim hE_id h3n h5n h23n
  · exact close_e2_onesq_wrap hp1 hp2 hp3 hp4 hp5 hp1_ge (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hn_M2]; ring)
      (by rw [hs_M2, sigma_one_sq hp1, sigma_one_pow1 hp2, sigma_one_pow1 hp3,
        sigma_one_pow1 hp4, sigma_one_pow1 hp5])
      hbound hprim hE_id h3n h5n h23n
  · exact close_e2_onesq_wrap hp2 hp1 hp3 hp4 hp5 (by omega) hp1_ge
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hn_M2]; ring)
      (by rw [hs_M2, sigma_one_pow1 hp1, sigma_one_sq hp2, sigma_one_pow1 hp3,
        sigma_one_pow1 hp4, sigma_one_pow1 hp5]; ring)
      hbound hprim hE_id h3n h5n h23n
  · exact close_e2_onesq_wrap hp3 hp1 hp2 hp4 hp5 (by omega) hp1_ge
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hn_M2]; ring)
      (by rw [hs_M2, sigma_one_pow1 hp1, sigma_one_pow1 hp2, sigma_one_sq hp3,
        sigma_one_pow1 hp4, sigma_one_pow1 hp5]; ring)
      hbound hprim hE_id h3n h5n h23n
  · exact close_e2_onesq_wrap hp4 hp1 hp2 hp3 hp5 (by omega) hp1_ge
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hn_M2]; ring)
      (by rw [hs_M2, sigma_one_pow1 hp1, sigma_one_pow1 hp2, sigma_one_pow1 hp3,
        sigma_one_sq hp4, sigma_one_pow1 hp5]; ring)
      hbound hprim hE_id h3n h5n h23n
  · exact close_e2_onesq_wrap hp5 hp1 hp2 hp3 hp4 (by omega) hp1_ge
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hn_M2]; ring)
      (by rw [hs_M2, sigma_one_pow1 hp1, sigma_one_pow1 hp2, sigma_one_pow1 hp3,
        sigma_one_pow1 hp4, sigma_one_sq hp5]; ring)
      hbound hprim hE_id h3n h5n h23n

private lemma close_e4_branch {n p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 E : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp1_ge : 265 ≤ p1) (hp2_ge : p1 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3)
    (hp4_ge : p3 + 2 ≤ p4) (hp5_ge : p4 + 2 ≤ p5)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) (ha5 : 0 < a5)
    (hcop23 : Nat.Coprime 525 (23 ^ 4))
    (hcop1 : Nat.Coprime (525 * 23 ^ 4) (p1 ^ a1))
    (hcop2 : Nat.Coprime (525 * 23 ^ 4 * p1 ^ a1) (p2 ^ a2))
    (hcop3 : Nat.Coprime (525 * 23 ^ 4 * p1 ^ a1 * p2 ^ a2) (p3 ^ a3))
    (hcop4 : Nat.Coprime (525 * 23 ^ 4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (p4 ^ a4))
    (hn_eq : n = 525 * 23 ^ 4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hsig_n : sigma 1 n = 992 * sigma 1 (23 ^ 4) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
      sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5))
    (hbound : n < 10 ^ 21) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE_pos : 0 < E) (hE_id : 2 * n + E = sigma 1 n) (hE_cases : E = 2 ∨ E = 14)
    (h3n : 3 ∣ n) (h5n : 5 ∣ n) (h23n : 23 ∣ n) : False := by
  have ha_sum_le : a1 + a2 + a3 + a4 + a5 ≤ 5 := by
    by_contra! hgt
    have hpow_ge : 265 ^ (a1 + a2 + a3 + a4 + a5) ≤
        p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
      have h1 : 265 ^ a1 ≤ p1 ^ a1 := Nat.pow_le_pow_left hp1_ge a1
      have h2 : 265 ^ a2 ≤ p2 ^ a2 := Nat.pow_le_pow_left (by omega) a2
      have h3 : 265 ^ a3 ≤ p3 ^ a3 := Nat.pow_le_pow_left (by omega) a3
      have h4 : 265 ^ a4 ≤ p4 ^ a4 := Nat.pow_le_pow_left (by omega) a4
      have h5 : 265 ^ a5 ≤ p5 ^ a5 := Nat.pow_le_pow_left (by omega) a5
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add] at hm
      exact hm
    have h6 : 265 ^ 6 ≤ 265 ^ (a1 + a2 + a3 + a4 + a5) := Nat.pow_le_pow_right (by decide) (by omega)
    have hn_ge : 146916525 * 265 ^ 6 ≤ n := by
      rw [hn_eq]
      have h1 : 146916525 = 525 * 23 ^ 4 := by decide
      have h2 := Nat.mul_le_mul_left 146916525 (le_trans h6 hpow_ge)
      linarith only [h2, h1,
        show 525 * 23 ^ 4 * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 =
          146916525 * (p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) by rw [h1]; ring]
    have hbig : 10 ^ 21 ≤ 146916525 * 265 ^ 6 := by decide +kernel
    exact not_lt_of_ge (le_trans hbig hn_ge) hbound
  have ha11 : a1 = 1 := by omega
  have ha21 : a2 = 1 := by omega
  have ha31 : a3 = 1 := by omega
  have ha41 : a4 = 1 := by omega
  have ha51 : a5 = 1 := by omega
  subst ha11 ha21 ha31 ha41 ha51
  have hn_M4 : n = 146916525 * p1 * p2 * p3 * p4 * p5 := by rw [hn_eq]; ring
  have hs_M4 : sigma 1 n = 290220512 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) := by
    rw [hsig_n, sigma_23_4, sigma_one_pow1 hp1, sigma_one_pow1 hp2, sigma_one_pow1 hp3,
      sigma_one_pow1 hp4, sigma_one_pow1 hp5]
  have hm1 := mod_filter_one hp1 hp1_ge (hs_M4.symm ▸ ⟨290220512 * (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩) h3n h5n h23n hE_id hE_cases
  have hm2 := mod_filter_one hp2 (by omega) (hs_M4.symm ▸ ⟨290220512 * (p1 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1), by ring⟩) h3n h5n h23n hE_id hE_cases
  have hm3 := mod_filter_one hp3 (by omega) (hs_M4.symm ▸ ⟨290220512 * (p1 + 1) * (p2 + 1) * (p4 + 1) * (p5 + 1), by ring⟩) h3n h5n h23n hE_id hE_cases
  have hm4 := mod_filter_one hp4 (by omega) (hs_M4.symm ▸ ⟨290220512 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p5 + 1), by ring⟩) h3n h5n h23n hE_id hE_cases
  have hp1_g : 271 ≤ p1 := good1_ge_271 hp1 hp1_ge hm1.1 hm1.2.1 hm1.2.2
  have hp2_g : 277 ≤ p2 := good1_next_277 hp2 (by omega) hm2.1 hm2.2.1 hm2.2.2
  have hp3_g : 283 ≤ p3 := good1_next_283 hp3 (by omega) hm3.1 hm3.2.1 hm3.2.2
  have hp4_lt : p4 < 1387 := by
    by_contra! hge
    have h1 : 146916525 * 271 * 277 * 283 * 567 ^ 2 ≤ n := by
      rw [hn_M4]
      have hsq : 567 ^ 2 ≤ p4 * p5 := by
        calc 567 ^ 2 = 567 * 567 := by ring
          _ ≤ p4 * p5 := Nat.mul_le_mul (by omega) (by omega)
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 146916525 hp1_g) hp2_g) hp3_g) hsq
      linarith only [hm,
        show 146916525 * p1 * p2 * p3 * (p4 * p5) = 146916525 * p1 * p2 * p3 * p4 * p5 by ring]
    have h2 : 10 ^ 21 ≤ 146916525 * 271 * 277 * 283 * 567 ^ 2 := by decide +kernel
    omega
  have hdef4 : 290220512 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) <
      2 * (146916525 * p1 * p2 * p3 * p4) := by
    have hlt : 146916525 * p1 * p2 * p3 * p4 < n := by
      rw [hn_M4]
      have h1 := Nat.mul_lt_mul_of_pos_left (by omega : 1 < p5) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
        (Nat.mul_pos (by decide : 0 < 146916525) hp1.pos) hp2.pos) hp3.pos) hp4.pos)
      simpa using h1
    have hsd := sigma_lt_two_of_proper_dvd hprim ⟨p5, hn_M4⟩ hlt
    have hsig4 : sigma 1 (146916525 * p1 * p2 * p3 * p4) =
        290220512 * (p1 + 1) * (p2 + 1) * (p3 + 1) * (p4 + 1) := by
      have h1 : (146916525 : ℕ) = 525 * 23 ^ 4 := by decide
      rw [h1]
      have c4 : Nat.Coprime (525 * 23 ^ 4 * p1 * p2 * p3) p4 := by simpa using hcop4
      have c3 : Nat.Coprime (525 * 23 ^ 4 * p1 * p2) p3 := by simpa using hcop3
      have c2 : Nat.Coprime (525 * 23 ^ 4 * p1) p2 := by simpa using hcop2
      have c1 : Nat.Coprime (525 * 23 ^ 4) p1 := by simpa using hcop1
      rw [sigma_mul c4, sigma_mul c3, sigma_mul c2, sigma_mul c1, sigma_mul hcop23,
        sigma_525, sigma_23_4, sigma_one_prime hp1, sigma_one_prime hp2,
        sigma_one_prime hp3, sigma_one_prime hp4]
    omega
  exact close_all1_core hp1 hp2 hp3 hp4 hp1_ge (by omega) (by omega) (by omega) (by omega)
    hp4_lt hm1 hm2 hm3 hm4 (by decide) hE_pos
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hE_cases)
    check_e4_ok (hn_M4 ▸ hbound) (by rw [← hn_M4, ← hs_M4]; exact hE_id) hdef4

private lemma close_unpacked {n e p1 a1 p2 a2 p3 a3 p4 a4 p5 a5 : ℕ}
    (he_ge : 1 ≤ e)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime)
    (hp1_ge : 265 ≤ p1) (hp2_ge : p1 + 2 ≤ p2) (hp3_ge : p2 + 2 ≤ p3)
    (hp4_ge : p3 + 2 ≤ p4) (hp5_ge : p4 + 2 ≤ p5)
    (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3) (ha4 : 0 < a4) (ha5 : 0 < a5)
    (hn_eq : n = 525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5)
    (hbound : n < 10 ^ 21) (hweird : n.Weird)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have h23p : Nat.Prime 23 := by norm_num
  have hndvd_23 : ¬ 23 ∣ 525 := not_dvd_525 h23p (by decide)
  have hndvd_p1 : ¬ p1 ∣ 525 * 23 ^ e := fun h => (hp1.dvd_mul.mp h).elim
    (not_dvd_525 hp1 (by omega)) (not_dvd_prime_pow_of_lt hp1 h23p (by omega))
  have hndvd_p2 : ¬ p2 ∣ 525 * 23 ^ e * p1 ^ a1 := fun h => (hp2.dvd_mul.mp h).elim
    (fun h' => (hp2.dvd_mul.mp h').elim (not_dvd_525 hp2 (by omega))
      (not_dvd_prime_pow_of_lt hp2 h23p (by omega)))
    (not_dvd_prime_pow_of_lt hp2 hp1 (by omega))
  have hndvd_p3 : ¬ p3 ∣ 525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 := fun h => (hp3.dvd_mul.mp h).elim
    (fun h' => (hp3.dvd_mul.mp h').elim
      (fun h'' => (hp3.dvd_mul.mp h'').elim (not_dvd_525 hp3 (by omega))
        (not_dvd_prime_pow_of_lt hp3 h23p (by omega)))
      (not_dvd_prime_pow_of_lt hp3 hp1 (by omega)))
    (not_dvd_prime_pow_of_lt hp3 hp2 (by omega))
  have hndvd_p4 : ¬ p4 ∣ 525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 := fun h =>
    (hp4.dvd_mul.mp h).elim
      (fun h' => (hp4.dvd_mul.mp h').elim
        (fun h'' => (hp4.dvd_mul.mp h'').elim
          (fun h''' => (hp4.dvd_mul.mp h''').elim (not_dvd_525 hp4 (by omega))
            (not_dvd_prime_pow_of_lt hp4 h23p (by omega)))
          (not_dvd_prime_pow_of_lt hp4 hp1 (by omega)))
        (not_dvd_prime_pow_of_lt hp4 hp2 (by omega)))
      (not_dvd_prime_pow_of_lt hp4 hp3 (by omega))
  have hndvd_p5 : ¬ p5 ∣ 525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 := fun h =>
    (hp5.dvd_mul.mp h).elim
      (fun h' => (hp5.dvd_mul.mp h').elim
        (fun h'' => (hp5.dvd_mul.mp h'').elim
          (fun h''' => (hp5.dvd_mul.mp h''').elim
            (fun h'''' => (hp5.dvd_mul.mp h'''').elim (not_dvd_525 hp5 (by omega))
              (not_dvd_prime_pow_of_lt hp5 h23p (by omega)))
            (not_dvd_prime_pow_of_lt hp5 hp1 (by omega)))
          (not_dvd_prime_pow_of_lt hp5 hp2 (by omega)))
        (not_dvd_prime_pow_of_lt hp5 hp3 (by omega)))
      (not_dvd_prime_pow_of_lt hp5 hp4 (by omega))
  have hcop23 : Nat.Coprime 525 (23 ^ e) := (h23p.coprime_iff_not_dvd.mpr hndvd_23).symm.pow_right e
  have hcop1 : Nat.Coprime (525 * 23 ^ e) (p1 ^ a1) := (hp1.coprime_iff_not_dvd.mpr hndvd_p1).symm.pow_right a1
  have hcop2 : Nat.Coprime (525 * 23 ^ e * p1 ^ a1) (p2 ^ a2) := (hp2.coprime_iff_not_dvd.mpr hndvd_p2).symm.pow_right a2
  have hcop3 : Nat.Coprime (525 * 23 ^ e * p1 ^ a1 * p2 ^ a2) (p3 ^ a3) := (hp3.coprime_iff_not_dvd.mpr hndvd_p3).symm.pow_right a3
  have hcop4 : Nat.Coprime (525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3) (p4 ^ a4) := (hp4.coprime_iff_not_dvd.mpr hndvd_p4).symm.pow_right a4
  have hcop5 : Nat.Coprime (525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4) (p5 ^ a5) := (hp5.coprime_iff_not_dvd.mpr hndvd_p5).symm.pow_right a5
  have hsig_n : sigma 1 n =
      992 * sigma 1 (23 ^ e) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
      sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) := by
    rw [hn_eq, sigma_mul hcop5, sigma_mul hcop4, sigma_mul hcop3, sigma_mul hcop2,
      sigma_mul hcop1, sigma_mul hcop23, sigma_525]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (Nat.mul_pos (by decide) (pow_pos (by decide) e))
      (pow_pos hp1.pos a1)) (pow_pos hp2.pos a2)) (pow_pos hp3.pos a3))
      (pow_pos hp4.pos a4)) (pow_pos hp5.pos a5)
  have hab : 2 * n < sigma 1 n := by
    have h1 := sum_properDivisors_add_self n hn_pos
    have h2 : n < ∑ i ∈ n.properDivisors, i := hweird.1
    rw [sigma_one_apply]
    omega
  have h23_ge : 23 ≤ 23 ^ e := le_trans le_rfl (Nat.le_self_pow (by omega) 23)
  have hp1_pow : p1 ≤ p1 ^ a1 := Nat.le_self_pow (by omega) p1
  have hp2_pow : p2 ≤ p2 ^ a2 := Nat.le_self_pow (by omega) p2
  have hp3_pow : p3 ≤ p3 ^ a3 := Nat.le_self_pow (by omega) p3
  have hp4_pow : p4 ≤ p4 ^ a4 := Nat.le_self_pow (by omega) p4
  have hp5_pow : p5 ≤ p5 ^ a5 := Nat.le_self_pow (by omega) p5
  have he_le4 : e ≤ 4 := by
    by_contra! hge
    have h1 : 23 ^ 5 ≤ 23 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 525 * 23 ^ 5 * 265 * 267 * 269 * 271 * 273 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul_left 525 h1) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
    have h3 : 10 ^ 21 ≤ 525 * 23 ^ 5 * 265 * 267 * 269 * 271 * 273 := by decide +kernel
    omega
  have hsig_ub :
      sigma 1 n * (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * 525 <
      992 * 23 * p1 * p2 * p3 * p4 * p5 * n := by
    have s23 := sigma_prime_pow_mul_sub_lt h23p e
    have s1 := sigma_prime_pow_mul_sub_lt hp1 a1
    have s2 := sigma_prime_pow_mul_sub_lt hp2 a2
    have s3 := sigma_prime_pow_mul_sub_lt hp3 a3
    have s4 := sigma_prime_pow_mul_sub_lt hp4 a4
    have s5 := sigma_prime_pow_mul_sub_lt hp5 a5
    have hprod := mul_lt_mul_nat (mul_lt_mul_nat
      (mul_lt_mul_nat (mul_lt_mul_nat (mul_lt_mul_nat s23 s1) s2) s3) s4) s5
    have hmul := Nat.mul_lt_mul_of_pos_left hprod (by decide : 0 < 992 * 525)
    rw [hsig_n, hn_eq]
    have hL : 992 * 525 * ((23 - 1) * sigma 1 (23 ^ e) * ((p1 - 1) * sigma 1 (p1 ^ a1)) *
        ((p2 - 1) * sigma 1 (p2 ^ a2)) * ((p3 - 1) * sigma 1 (p3 ^ a3)) *
        ((p4 - 1) * sigma 1 (p4 ^ a4)) * ((p5 - 1) * sigma 1 (p5 ^ a5))) =
      992 * sigma 1 (23 ^ e) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
        sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5) *
        (22 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * 525 := by ring
    have hR : 992 * 525 * (23 * 23 ^ e * (p1 * p1 ^ a1) * (p2 * p2 ^ a2) *
        (p3 * p3 ^ a3) * (p4 * p4 ^ a4) * (p5 * p5 ^ a5)) =
      992 * 23 * p1 * p2 * p3 * p4 * p5 *
        (525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) := by ring
    linarith only [hmul, hL, hR]
  have hsum_lt : ∑ i ∈ n.divisors, i < 3 * n := by
    rw [← sigma_one_apply]
    exact sigma_ratio_bound hsig_ub hp1_ge (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide +kernel)
  have hp1_le : p1 ≤ 404 := by
    by_contra! hge
    have hlt2 : sigma 1 n < 2 * n := sigma_ratio_bound hsig_ub (by omega : 405 ≤ p1) (by omega)
      (by omega) (by omega) (by omega) (by decide) (by decide +kernel)
    omega
  have h23_12075 : 12075 ≤ 525 * 23 ^ e := Nat.mul_le_mul_left 525 h23_ge
  have hp2_le : p2 ≤ 4206 := by
    by_contra! hge
    have h1 : 12075 * 265 * 4207 ^ 4 ≤ n := by
      rw [hn_eq]
      have h4 : 4207 ^ 4 ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
        calc 4207 ^ 4 = 4207 * 4207 * 4207 * 4207 := by ring
          _ ≤ p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul h23_12075 (by omega : 265 ≤ p1 ^ a1)) h4
      linarith only [hmul,
        show 525 * 23 ^ e * p1 ^ a1 * (p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5) =
          525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 by ring]
    have h2 : 10 ^ 21 ≤ 12075 * 265 * 4207 ^ 4 := by decide +kernel
    omega
  have hp3_le : p3 ≤ 10540 := by
    by_contra! hge
    have h1 : 12075 * 265 * 267 * 10541 ^ 3 ≤ n := by
      rw [hn_eq]
      have h3 : 10541 ^ 3 ≤ p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
        calc 10541 ^ 3 = 10541 * 10541 * 10541 := by ring
          _ ≤ p3 ^ a3 * p4 ^ a4 * p5 ^ a5 :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h23_12075 (by omega : 265 ≤ p1 ^ a1))
        (by omega : 267 ≤ p2 ^ a2)) h3
      linarith only [hmul,
        show 525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * (p3 ^ a3 * p4 ^ a4 * p5 ^ a5) =
          525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 by ring]
    have h2 : 10 ^ 21 ≤ 12075 * 265 * 267 * 10541 ^ 3 := by decide +kernel
    omega
  have hp4_le : p4 ≤ 65965 := by
    by_contra! hge
    have h1 : 12075 * 265 * 267 * 269 * 65966 ^ 2 ≤ n := by
      rw [hn_eq]
      have h2 : 65966 ^ 2 ≤ p4 ^ a4 * p5 ^ a5 := by
        calc 65966 ^ 2 = 65966 * 65966 := by ring
          _ ≤ p4 ^ a4 * p5 ^ a5 := Nat.mul_le_mul (by omega) (by omega)
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h23_12075
        (by omega : 265 ≤ p1 ^ a1)) (by omega : 267 ≤ p2 ^ a2)) (by omega : 269 ≤ p3 ^ a3)) h2
      linarith only [hmul,
        show 525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * (p4 ^ a4 * p5 ^ a5) =
          525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 by ring]
    have h2 : 10 ^ 21 ≤ 12075 * 265 * 267 * 269 * 65966 ^ 2 := by decide +kernel
    omega
  have hp5_le : p5 ≤ 16065000 := by
    by_contra! hge
    have h1 : 12075 * 265 * 267 * 269 * 271 * 16065001 ≤ n := by
      rw [hn_eq]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h23_12075
        (by omega : 265 ≤ p1 ^ a1)) (by omega : 267 ≤ p2 ^ a2)) (by omega : 269 ≤ p3 ^ a3))
        (by omega : 271 ≤ p4 ^ a4)) (by omega : 16065001 ≤ p5 ^ a5)
    have h2 : 10 ^ 21 ≤ 12075 * 265 * 267 * 269 * 271 * 16065001 := by decide +kernel
    omega
  have hs23_ge : 24 ≤ sigma 1 (23 ^ e) := sigma_prime_pow_ge h23p he_ge
  have hs1_ge : 266 ≤ sigma 1 (p1 ^ a1) := le_trans (by omega) (sigma_prime_pow_ge hp1 ha1)
  have hs2_ge : 268 ≤ sigma 1 (p2 ^ a2) := le_trans (by omega) (sigma_prime_pow_ge hp2 ha2)
  have hs3_ge : 270 ≤ sigma 1 (p3 ^ a3) := le_trans (by omega) (sigma_prime_pow_ge hp3 ha3)
  have hs4_ge : 272 ≤ sigma 1 (p4 ^ a4) := le_trans (by omega) (sigma_prime_pow_ge hp4 ha4)
  have hcov1 := lift_prime_pow (by decide) h23p hndvd_23 he_ge (by decide) (by decide) base525_cov
  have hU1_ge : 10776 ≤ 449 * sigma 1 (23 ^ e) := Nat.mul_le_mul_left 449 hs23_ge
  have hcov2 := lift_prime_pow (Nat.mul_pos (by decide) (pow_pos (by decide) e)) hp1 hndvd_p1 ha1
    (by decide) (by omega) hcov1
  have hU2_ge : 2866416 ≤ 449 * sigma 1 (23 ^ e) * sigma 1 (p1 ^ a1) := Nat.mul_le_mul hU1_ge hs1_ge
  have hcov3 := lift_prime_pow
    (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e)) (pow_pos hp1.pos a1))
    hp2 hndvd_p2 ha2 (by decide) (by omega) hcov2
  have hU3_ge : 768199488 ≤ 449 * sigma 1 (23 ^ e) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) :=
    Nat.mul_le_mul hU2_ge hs2_ge
  have hcov4 := lift_prime_pow
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e))
      (pow_pos hp1.pos a1)) (pow_pos hp2.pos a2))
    hp3 hndvd_p3 ha3 (by decide) (by omega) hcov3
  have hU4_ge : 207413861760 ≤
      449 * sigma 1 (23 ^ e) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 (p3 ^ a3) :=
    Nat.mul_le_mul hU3_ge hs3_ge
  have hcov5 := lift_prime_pow
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) e))
      (pow_pos hp1.pos a1)) (pow_pos hp2.pos a2)) (pow_pos hp3.pos a3))
    hp4 hndvd_p4 ha4 (by decide) (by omega) hcov4
  have hU5_ge : 56416570398720 ≤
      449 * sigma 1 (23 ^ e) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
        sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) :=
    Nat.mul_le_mul hU4_ge hs4_ge
  have hcov6 := lift_prime_pow
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
      (pow_pos (by decide) e)) (pow_pos hp1.pos a1)) (pow_pos hp2.pos a2))
      (pow_pos hp3.pos a3)) (pow_pos hp4.pos a4))
    hp5 hndvd_p5 ha5 (by decide) (by omega) hcov5
  rw [← hn_eq] at hcov6
  set E : ℕ := sigma 1 n - 2 * n
  have hE_pos : 0 < E := by omega
  have hE_id : 2 * n + E = sigma 1 n := by omega
  have hE_even : Even E := by
    have h2sig : 2 ∣ sigma 1 n := by
      rw [hsig_n]
      exact ⟨496 * sigma 1 (23 ^ e) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
        sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5), by ring⟩
    rcases h2sig with ⟨m, hm⟩
    exact ⟨m - n, by omega⟩
  have hE_lt18 : E < 18 := by
    by_contra! hge
    set U6 := 449 * sigma 1 (23 ^ e) * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
      sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5)
    have hU6_eq : 992 * U6 = 449 * sigma 1 n := by
      dsimp only [U6]; rw [hsig_n]; ring
    have hsig_lt3 : sigma 1 n < 3 * n := by rwa [sigma_one_apply]
    have hE_le : E ≤ U6 := by omega
    have hsub := hcov6 E hge hE_le
    rw [show E = (∑ i ∈ n.divisors, i) - 2 * n by rw [← sigma_one_apply]] at hsub
    exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt hsub
  have hE_cases : E = 2 ∨ E = 14 := by
    rcases even_lt_18_cases E hE_pos hE_lt18 hE_even with h2 | h14 | hsub525
    · exact Or.inl h2
    · exact Or.inr h14
    · exfalso
      have h525_sub : (525 : ℕ).divisors ⊆ n.divisors := by
        intro d hd
        rw [Nat.mem_divisors] at hd ⊢
        refine ⟨dvd_trans hd.1 ?_, hn_pos.ne'⟩
        rw [hn_eq]
        exact ⟨23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by ring⟩
      have hsub := isSubsetSum_mono h525_sub hsub525
      rw [show E = (∑ i ∈ n.divisors, i) - 2 * n by rw [← sigma_one_apply]] at hsub
      exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt hsub
  have h3n : 3 ∣ n := by
    rw [hn_eq]; exact ⟨175 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by ring⟩
  have h5n : 5 ∣ n := by
    rw [hn_eq]; exact ⟨105 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by ring⟩
  have h7n : 7 ∣ n := by
    rw [hn_eq]; exact ⟨75 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5, by ring⟩
  have h23n : 23 ∣ n := by
    rw [hn_eq]
    have h23e : 23 ∣ 23 ^ e := dvd_pow_self 23 (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h23e 525) _) _) _) _) _
  have he_cases : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
  rcases he_cases with rfl | rfl | rfl | rfl
  · have h3s : 3 ∣ sigma 1 n := by
      rw [hsig_n, sigma_23_1]
      exact ⟨992 * 8 * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
        sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5), by ring⟩
    have h3E : 3 ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3n 2)).mp (hE_id.symm ▸ h3s)
    rcases hE_cases with h | h <;> rw [h] at h3E <;> omega
  · exact close_e2_branch hp1 hp2 hp3 hp4 hp5 hp1_ge hp2_ge hp3_ge hp4_ge hp5_ge
      ha1 ha2 ha3 ha4 ha5 hcop23 hcop1 hcop2 hcop3 hcop4 hn_eq hsig_n
      hbound hab hprim hE_id hE_cases h3n h5n h7n h23n
  · have h3s : 3 ∣ sigma 1 n := by
      rw [hsig_n, sigma_23_3]
      exact ⟨992 * 4240 * sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) *
        sigma 1 (p3 ^ a3) * sigma 1 (p4 ^ a4) * sigma 1 (p5 ^ a5), by ring⟩
    have h3E : 3 ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right h3n 2)).mp (hE_id.symm ▸ h3s)
    rcases hE_cases with h | h <;> rw [h] at h3E <;> omega
  · exact close_e4_branch hp1 hp2 hp3 hp4 hp5 hp1_ge hp2_ge hp3_ge hp4_ge hp5_ge
      ha1 ha2 ha3 ha4 ha5 hcop23 hcop1 hcop2 hcop3 hcop4 hn_eq hsig_n
      hbound hprim hE_pos hE_id hE_cases h3n h5n h23n

theorem close_branch :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro xs ys ⟨hslots, hys_fold, hys_len⟩ _
  dsimp only
  intro hbound hweird hprim
  rcases List.forall₂_cons_left_iff.mp hslots with ⟨x1, xs1, hx1, hslots1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots1 with ⟨x2, xs2, hx2, hslots2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots2 with ⟨x3, xs3, hx3, hslots3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hslots3 with ⟨x4, xs4, hx4, hslots4, rfl⟩
  have hxs4 : xs4 = [] := List.forall₂_nil_left_iff.mp hslots4
  subst hxs4
  rcases x1 with ⟨q1, e1⟩
  rcases x2 with ⟨q2, e2⟩
  rcases x3 with ⟨q3, e3⟩
  rcases x4 with ⟨q4, e⟩
  have hq1 : q1 = 3 := hx1.2.1.symm
  have he1 : e1 = 1 := (hx1.2.2.2 rfl).symm
  have hq2 : q2 = 5 := hx2.2.1.symm
  have he2 : e2 = 2 := (hx2.2.2.2 rfl).symm
  have hq3 : q3 = 7 := hx3.2.1.symm
  have he3 : e3 = 1 := (hx3.2.2.2 rfl).symm
  have hq4 : q4 = 23 := hx4.2.1.symm
  have he_ge : 1 ≤ e := hx4.2.2.1
  subst hq1 he1 hq2 he2 hq3 he3 hq4
  rcases ys with _ | ⟨⟨p1, a1⟩, ys1⟩
  · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, a2⟩, ys2⟩
  · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, a3⟩, ys3⟩
  · simp at hys_len
  rcases ys3 with _ | ⟨⟨p4, a4⟩, ys4⟩
  · simp at hys_len
  rcases ys4 with _ | ⟨⟨p5, a5⟩, ys5⟩
  · simp at hys_len
  have hys5 : ys5 = [] := by simpa using hys_len
  subst hys5
  simp only [List.foldr_cons, List.foldr_nil] at hys_fold
  obtain ⟨hp1_ge, _, hp1, _, ha1, hp2_ge, _, hp2, _, ha2, hp3_ge, _, hp3, _, ha3,
    hp4_ge, _, hp4, _, ha4, hp5_ge, _, hp5, _, ha5, _⟩ := hys_fold
  have hn_eq : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      ([(3, 1), (5, 2), (7, 1), (23, e)] ++
       [(p1, a1), (p2, a2), (p3, a3), (p4, a4), (p5, a5)])).prod =
      525 * 23 ^ e * p1 ^ a1 * p2 ^ a2 * p3 ^ a3 * p4 ^ a4 * p5 ^ a5 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  exact close_unpacked he_ge hp1 hp2 hp3 hp4 hp5 hp1_ge hp2_ge hp3_ge hp4_ge hp5_ge
    ha1 ha2 ha3 ha4 ha5 hn_eq hbound hweird hprim

end OMA.E470_525_23_265

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H3_R2_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 :=
  OMA.E470_525_23_265.close_branch
