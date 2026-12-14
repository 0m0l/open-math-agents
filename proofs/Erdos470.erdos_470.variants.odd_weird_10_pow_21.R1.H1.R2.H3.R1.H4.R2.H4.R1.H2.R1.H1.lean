import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace OddWeirdExponent21

/-- The largest cofactor below 10^21 after removing 3^21. -/
private def limit : ℕ := 95599066359

private def eligiblePrimes : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
    173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
    257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347,
    349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
    439, 443]

private def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geometric p e + p ^ (e + 1)

private theorem pow_le_geometric (p e : ℕ) : p ^ e ≤ geometric p e := by
  cases e with
  | zero => simp [geometric]
  | succ e => simp only [geometric]; omega

private theorem geometric_eq_sum (p e : ℕ) :
    geometric p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geometric]
  | succ e ih => rw [Finset.sum_range_succ, geometric, ih]

private def weightedProd (e : ℕ → ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => p ^ e p).prod

private def weightedSigma (e : ℕ → ℕ) (ps : List ℕ) : ℕ :=
  (ps.map fun p => geometric p (e p)).prod

private theorem weightedProd_le_weightedSigma (e : ℕ → ℕ) (ps : List ℕ) :
    weightedProd e ps ≤ weightedSigma e ps := by
  induction ps with
  | nil => simp [weightedProd, weightedSigma]
  | cons p ps ih =>
    exact Nat.mul_le_mul (pow_le_geometric p (e p)) ih

private theorem prod_le_weightedProd (e : ℕ → ℕ) {ps : List ℕ}
    (he : ∀ p ∈ ps, 0 < e p) : ps.prod ≤ weightedProd e ps := by
  induction ps with
  | nil => simp [weightedProd]
  | cons p ps ih =>
    have hp : 1 ≤ e p := he p (by simp)
    have hpow : p ≤ p ^ e p := by
      cases p with
      | zero => simp
      | succ p => simpa using Nat.pow_le_pow_right (by omega : 0 < p + 1) hp
    exact Nat.mul_le_mul hpow (ih fun q hq => he q (by simp [hq]))

private theorem take_prod_shift {p : ℕ} {ps : List ℕ} {k : ℕ}
    (hk : k ≤ ps.length) (h : ∀ q ∈ ps, p ≤ q) :
    ((p :: ps).take k).prod ≤ (ps.take k).prod := by
  cases k with
  | zero => simp
  | succ k =>
    have hkm : k < ps.length := by omega
    have hq : p ≤ ps[k] := h _ (List.getElem_mem hkm)
    rw [List.take_succ_cons, ← List.take_concat_get hkm, List.concat_eq_append, List.prod_append]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left ((ps.take k).prod) hq

private theorem take_prod_le_sublist {ps qs : List ℕ} (h : qs.Sublist ps)
    (hs : ps.Pairwise (· ≤ ·)) : (ps.take qs.length).prod ≤ qs.prod := by
  induction h with
  | slnil => simp
  | @cons qs ps p h ih =>
    rw [List.pairwise_cons] at hs
    exact (take_prod_shift h.length_le hs.1).trans (ih hs.2)
  | @cons_cons qs ps p h ih =>
    rw [List.pairwise_cons] at hs
    simpa [List.take_succ_cons] using Nat.mul_le_mul_left p (ih hs.2)

/-- Here b is the cofactor and s is its divisor sum. The two fixed coefficients
express deficiency of 3^20 * b. -/
private def deficientThird (b s : ℕ) : Bool :=
  decide (5230176601 * s < 6973568802 * b)

private def window (b s : ℕ) : Bool :=
  decide (20920706406 * b < 15690529804 * s) && deficientThird b s

/-- Search sorted prime supports. A branch can only survive if its cheapest
completion fits the cofactor bound and its current product passes the deficiency test. -/
private def scan : List ℕ → ℕ → ℕ → ℕ → Bool
  | _, 0, b, s => window b s
  | [], _ + 1, _, _ => false
  | p :: ps, k + 1, b, s =>
    if limit < b * ((p :: ps).take (k + 1)).prod then false else
      scan ps (k + 1) b s ||
        (List.range 12).any (fun e =>
          let b' := b * p ^ (e + 1)
          let s' := s * geometric p (e + 1)
          if limit < b' * (ps.take k).prod || !deficientThird b' s' then false
          else scan ps k b' s')

private theorem prefix_bound {ps qs : List ℕ} (h : qs.Sublist ps)
    (hs : ps.Pairwise (· ≤ ·)) (e : ℕ → ℕ) (b : ℕ)
    (he : ∀ p ∈ qs, 0 < e p) (hb : b * weightedProd e qs ≤ limit) :
    b * (ps.take qs.length).prod ≤ limit :=
  (Nat.mul_le_mul_left b ((take_prod_le_sublist h hs).trans (prod_le_weightedProd e he))).trans hb

private theorem deficient_prefix {b s : ℕ} (e : ℕ → ℕ) (qs : List ℕ)
    (h : 5230176601 * (s * weightedSigma e qs) < 6973568802 * (b * weightedProd e qs)) :
    deficientThird b s = true := by
  simp only [deficientThird, decide_eq_true_eq]
  by_contra! hbad
  have hmul := Nat.mul_le_mul hbad (weightedProd_le_weightedSigma e qs)
  rw [Nat.mul_assoc, Nat.mul_assoc] at hmul
  exact (not_le_of_gt h) hmul

private theorem scan_complete {ps qs : List ℕ} (h : qs.Sublist ps)
    (hs : ps.Pairwise (· ≤ ·)) (e : ℕ → ℕ)
    (he : ∀ p ∈ qs, 0 < e p ∧ e p ≤ 12) (b s : ℕ)
    (hb : b * weightedProd e qs ≤ limit)
    (ha : window (b * weightedProd e qs) (s * weightedSigma e qs) = true) :
    scan ps qs.length b s = true := by
  induction h generalizing b s with
  | slnil => simpa [scan, weightedProd, weightedSigma] using ha
  | @cons qs ps p h ih =>
    cases qs with
    | nil => simpa [scan, weightedProd, weightedSigma] using ha
    | cons q qs =>
      have hbound := prefix_bound (List.Sublist.cons p h) hs e b (fun q hq => (he q hq).1) hb
      rw [List.pairwise_cons] at hs
      simp only [List.length_cons] at hbound
      rw [List.length_cons, scan, if_neg (not_lt_of_ge hbound)]
      exact (Bool.or_eq_true _ _).mpr (Or.inl (ih hs.2 he b s hb ha))
  | @cons_cons qs ps p h ih =>
    have hbound := prefix_bound (List.Sublist.cons_cons p h) hs e b (fun q hq => (he q hq).1) hb
    have htail : ∀ q ∈ qs, 0 < e q ∧ e q ≤ 12 := fun q hq => he q (List.mem_cons_of_mem _ hq)
    have hp := he p List.mem_cons_self
    rw [List.pairwise_cons] at hs
    have hpow : b * p ^ e p * weightedProd e qs ≤ limit := by
      simpa only [weightedProd, List.map_cons, List.prod_cons, Nat.mul_assoc] using hb
    have htest : window (b * p ^ e p * weightedProd e qs)
        (s * geometric p (e p) * weightedSigma e qs) = true := by
      simpa only [weightedProd, weightedSigma, List.map_cons, List.prod_cons, Nat.mul_assoc] using ha
    have hpartial : deficientThird (b * p ^ e p) (s * geometric p (e p)) = true := by
      apply deficient_prefix e qs
      exact of_decide_eq_true ((Bool.and_eq_true _ _).mp htest).2
    have htailbound := prefix_bound h hs.2 e (b * p ^ e p) (fun q hq => (htail q hq).1) hpow
    have hindex : e p - 1 + 1 = e p := by omega
    simp only [List.length_cons] at hbound
    rw [List.length_cons, scan, if_neg (not_lt_of_ge hbound)]
    apply (Bool.or_eq_true _ _).mpr
    right
    apply List.any_eq_true.2
    refine ⟨e p - 1, List.mem_range.2 (by omega), ?_⟩
    simp only [hindex, hpartial, Bool.not_true, Bool.or_false, decide_eq_false (not_lt_of_ge htailbound),
      Bool.false_eq_true, if_false]
    exact ih hs.2 htail _ _ hpow htest

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem certificate :
    (List.range 12).any (fun e => scan eligiblePrimes 7 (7 ^ (e + 1))
      (geometric 7 (e + 1))) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem eligiblePrimes_eq :
    eligiblePrimes = (List.range 444).filter (fun p => decide (11 ≤ p ∧ p.minFac = p)) := by
  decide +kernel

private theorem excluding_window {ps : List ℕ} (e : ℕ → ℕ)
    (hlen : ps.length = 8) (hs : ps.Pairwise (· < ·))
    (hprime : ∀ p ∈ ps, 7 ≤ p ∧ p.Prime) (h7 : 7 ∈ ps)
    (he : ∀ p ∈ ps, 0 < e p ∧ e p ≤ 12)
    (hb : weightedProd e ps ≤ limit) :
    window (weightedProd e ps) (weightedSigma e ps) = false := by
  obtain ⟨p0, ps0, rfl, h0⟩ := List.length_eq_succ_iff.mp hlen
  obtain ⟨p1, ps1, rfl, h1⟩ := List.length_eq_succ_iff.mp h0
  obtain ⟨p2, ps2, rfl, h2⟩ := List.length_eq_succ_iff.mp h1
  obtain ⟨p3, ps3, rfl, h3⟩ := List.length_eq_succ_iff.mp h2
  obtain ⟨p4, ps4, rfl, h4⟩ := List.length_eq_succ_iff.mp h3
  obtain ⟨p5, ps5, rfl, h5⟩ := List.length_eq_succ_iff.mp h4
  obtain ⟨p6, ps6, rfl, h6⟩ := List.length_eq_succ_iff.mp h5
  obtain ⟨p7, ps7, rfl, h7len⟩ := List.length_eq_succ_iff.mp h6
  obtain rfl := List.length_eq_zero_iff.mp h7len
  have hp0 : p0 = 7 := by
    have hmin := (hprime p0 (by simp)).1
    rcases List.mem_cons.1 h7 with rfl | htail
    · rfl
    · have hlt := (List.pairwise_cons.1 hs).1 _ htail
      omega
  subst p0
  have h01 : 7 < p1 := (List.pairwise_cons.1 hs).1 _ (by simp)
  have h12 : p1 < p2 := (List.pairwise_cons.1 hs.tail).1 _ (by simp)
  have h23 : p2 < p3 := (List.pairwise_cons.1 hs.tail.tail).1 _ (by simp)
  have h34 : p3 < p4 := (List.pairwise_cons.1 hs.tail.tail.tail).1 _ (by simp)
  have h45 : p4 < p5 := (List.pairwise_cons.1 hs.tail.tail.tail.tail).1 _ (by simp)
  have h56 : p5 < p6 := (List.pairwise_cons.1 hs.tail.tail.tail.tail.tail).1 _ (by simp)
  have h67 : p6 < p7 := (List.pairwise_cons.1 hs.tail.tail.tail.tail.tail.tail).1 _ (by simp)
  have h11 : 11 ≤ p1 := by
    have hp := (hprime p1 (by simp)).2
    by_contra! h
    interval_cases p1 <;> norm_num at hp
  have h13 : 13 ≤ p2 := by
    have hp := (hprime p2 (by simp)).2
    have hlow : 12 ≤ p2 := by omega
    by_contra! h
    interval_cases p2
    norm_num at hp
  have h17 : 17 ≤ p3 := by
    have hp := (hprime p3 (by simp)).2
    have hlow : 14 ≤ p3 := by omega
    by_contra! h
    interval_cases p3 <;> norm_num at hp
  have h19 : 19 ≤ p4 := by
    have hp := (hprime p4 (by simp)).2
    have hlow : 18 ≤ p4 := by omega
    by_contra! h
    interval_cases p4
    norm_num at hp
  have hprime23 : 23 ≤ p5 := by
    have hp := (hprime p5 (by simp)).2
    have hlow : 20 ≤ p5 := by omega
    by_contra! h
    interval_cases p5 <;> norm_num at hp
  have h29 : 29 ≤ p6 := by
    have hp := (hprime p6 (by simp)).2
    have hlow : 24 ≤ p6 := by omega
    by_contra! h
    interval_cases p6 <;> norm_num at hp
  have hlo : 215656441 * p7 ≤ ([7, p1, p2, p3, p4, p5, p6, p7] : List ℕ).prod := by
    calc
      _ = 7 * (11 * (13 * (17 * (19 * (23 * (29 * p7)))))) := by ring
      _ ≤ _ := by simp only [List.prod_cons, List.prod_nil, Nat.mul_one]; gcongr
  have hbound := hlo.trans ((prod_le_weightedProd e (fun p hp => (he p hp).1)).trans hb)
  have h443 : p7 ≤ 443 := by
    unfold limit at hbound
    omega
  let qs := [p1, p2, p3, p4, p5, p6, p7]
  have hqs : qs.Pairwise (· < ·) := hs.tail
  have hsubset : ∀ p ∈ qs, p ∈ eligiblePrimes := by
    intro p hp
    have hprime' := (hprime p (List.mem_cons_of_mem _ hp)).2
    have hp11 : 11 ≤ p := by
      simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hp443 : p ≤ 443 := by
      simp only [qs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rw [eligiblePrimes_eq, List.mem_filter]
    exact ⟨List.mem_range.2 (by omega), decide_eq_true ⟨hp11, hprime'.minFac_eq⟩⟩
  have hsortedCert : eligiblePrimes.Pairwise (· ≤ ·) := by decide
  have hsub : qs.Sublist eligiblePrimes :=
    List.sublist_of_subperm_of_pairwise (hqs.nodup.subperm hsubset) (hqs.imp Nat.le_of_lt) hsortedCert
  cases hwin : window (weightedProd e (7 :: qs)) (weightedSigma e (7 :: qs)) with
  | false => rfl
  | true =>
    have hh := he 7 List.mem_cons_self
    have he7 : e 7 - 1 + 1 = e 7 := by omega
    have ht := scan_complete hsub hsortedCert e
      (fun p hp => he p (List.mem_cons_of_mem _ hp)) (7 ^ e 7) (geometric 7 (e 7)) hb hwin
    have hex : (List.range 12).any (fun j => scan eligiblePrimes 7 (7 ^ (j + 1))
        (geometric 7 (j + 1))) = true := by
      apply List.any_eq_true.2
      refine ⟨e 7 - 1, List.mem_range.2 (by omega), ?_⟩
      rw [he7]
      exact ht
    have hImpossible : false = true := Eq.trans certificate.symm hex
    exact (Bool.false_ne_true hImpossible).elim

open ArithmeticFunction
open scoped sigma

private theorem sigma_prime_power {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) = geometric p e :=
  (sigma_one_apply_prime_pow hp).trans (geometric_eq_sum p e).symm

private theorem sigma_of_sorted_factors {b : ℕ} (hb : b ≠ 0) :
    σ 1 b = weightedSigma b.factorization (b.primeFactors.sort (· ≤ ·)) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hb]
  simp only [Nat.mul_one, ← geometric_eq_sum]
  rw [weightedSigma, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]

private theorem product_of_sorted_factors {b : ℕ} (hb : b ≠ 0) :
    weightedProd b.factorization (b.primeFactors.sort (· ≤ ·)) = b := by
  rw [weightedProd, ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  exact (Nat.prod_primeFactors_pow_factorization hb).symm

private theorem cofactor_window {b : ℕ}
    (h3 : ¬ 3 ∣ b)
    (ha : (3 ^ 21 * b).Abundant) (hd : (3 ^ 20 * b).Deficient) :
    window b (σ 1 b) = true := by
  have hp : Nat.Prime 3 := by decide
  have hs (k : ℕ) : σ 1 (3 ^ k * b) = geometric 3 k * σ 1 b := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd h3).symm,
      sigma_prime_power hp]
  have hS21 : 2 * (3 ^ 21 * b) < σ 1 (3 ^ 21 * b) := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hS20 : σ 1 (3 ^ 20 * b) < 2 * (3 ^ 20 * b) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold Nat.Deficient at hd
    omega
  rw [hs] at hS21 hS20
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · apply decide_eq_true
    have hG : geometric 3 21 = 15690529804 := by decide +kernel
    have hN : 2 * (3 : ℕ) ^ 21 = 20920706406 := by decide
    simpa only [hG, ← Nat.mul_assoc, hN] using hS21
  · apply decide_eq_true
    have hG : geometric 3 20 = 5230176601 := by decide +kernel
    have hN : 2 * (3 : ℕ) ^ 20 = 6973568802 := by decide
    simpa only [hG, ← Nat.mul_assoc, hN] using hS20

set_option maxHeartbeats 600000 in
private theorem no_abundant_case (n : ℕ) (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (hc : n.primeFactors.card = 9)
    (h5 : ¬ 5 ∣ n) (h7 : 7 ∣ n) (hex : n.factorization 3 = 21) : False := by
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  obtain ⟨b, hb_def⟩ := (hp3.pow_dvd_iff_le_factorization hn0).2 (le_of_eq hex.symm)
  have hb : b ≠ 0 := by
    intro hz
    exact hn0 (by simp [hb_def, hz])
  have h3b : ¬ 3 ∣ b := by
    intro hm
    have hmul := Nat.factorization_mul (pow_ne_zero 21 hp3.ne_zero) hb
    have h_at_three := congrArg (fun f : ℕ →₀ ℕ => f 3) hmul
    rw [← hb_def, hex, Finsupp.add_apply, hp3.factorization_pow,
      Finsupp.single_eq_same] at h_at_three
    have hpos := hp3.factorization_pos_of_dvd hb hm
    omega
  have hn_pf : n.primeFactors = insert 3 b.primeFactors := by
    have hthree : (3 : ℕ).primeFactors = {3} := hp3.primeFactors
    rw [hb_def, Nat.primeFactors_mul (pow_ne_zero _ hp3.ne_zero) hb,
      Nat.primeFactors_pow _ (by decide : 21 ≠ 0), hthree]
    ext p
    simp
  have hb_card : b.primeFactors.card = 8 := by
    have hmem : 3 ∉ b.primeFactors := fun h => h3b (Nat.dvd_of_mem_primeFactors h)
    rw [hn_pf, Finset.card_insert_of_notMem hmem] at hc
    omega
  have hb_limit : b ≤ limit := by
    rw [hb_def] at hn
    by_contra! h
    have hmin : (10 : ℕ) ^ 21 ≤ 3 ^ 21 * (limit + 1) := by decide +kernel
    have hlarge := hmin.trans (Nat.mul_le_mul_left (3 ^ 21) h)
    exact (not_le_of_gt hn) hlarge
  have hproper : 3 ^ 20 * b ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors, hb_def]
    constructor
    · refine ⟨3, ?_⟩
      rw [show (3 : ℕ) ^ 21 = 3 ^ 20 * 3 from rfl, Nat.mul_right_comm]
    · exact Nat.mul_lt_mul_of_pos_right (by decide +kernel) (Nat.pos_of_ne_zero hb)
  let ps := b.primeFactors.sort (· ≤ ·)
  have hp_mem (p : ℕ) (hp : p ∈ ps) : p.Prime ∧ p ∣ b := by
    have hm := Nat.mem_primeFactors.1 ((Finset.mem_sort (· ≤ ·)).1 hp)
    exact ⟨hm.1, hm.2.1⟩
  have hb_dvd : b ∣ n := ⟨3 ^ 21, by rw [hb_def, Nat.mul_comm]⟩
  have hp_small (p : ℕ) (hp : p ∈ ps) : 7 ≤ p ∧ p.Prime := by
    obtain ⟨hp, hpb⟩ := hp_mem p hp
    refine ⟨?_, hp⟩
    by_contra! h
    have hlow := hp.two_le
    interval_cases p
    · exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (hpb.trans hb_dvd))
    · exact h3b hpb
    · norm_num at hp
    · exact h5 (hpb.trans hb_dvd)
    · norm_num at hp
  have h7_mem : 7 ∈ ps := by
    have h7n := Nat.mem_primeFactors.2 ⟨hp7, h7, hn0⟩
    rw [hn_pf, Finset.mem_insert] at h7n
    exact (Finset.mem_sort (· ≤ ·)).2 (h7n.resolve_left (by decide))
  have h_exponents (p : ℕ) (hp : p ∈ ps) :
      0 < b.factorization p ∧ b.factorization p ≤ 12 := by
    obtain ⟨hprime, hdiv⟩ := hp_mem p hp
    refine ⟨hprime.factorization_pos_of_dvd hb hdiv, ?_⟩
    by_contra! hl
    have hdvd := (hprime.pow_dvd_iff_le_factorization hb).2 (show 13 ≤ b.factorization p by omega)
    have hlower : (7 : ℕ) ^ 13 ≤ p ^ 13 := Nat.pow_le_pow_left (hp_small p hp).1 13
    have hbound := hlower.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdvd).trans hb_limit)
    have himpossible : ¬ (7 : ℕ) ^ 13 ≤ limit := by decide +kernel
    exact himpossible hbound
  have hlen : ps.length = 8 := (Finset.length_sort (· ≤ ·)).trans hb_card
  have hfalse := excluding_window b.factorization hlen
    (Finset.sortedLT_sort _).pairwise hp_small h7_mem h_exponents
    ((product_of_sorted_factors hb).le.trans hb_limit)
  rw [product_of_sorted_factors hb, ← sigma_of_sorted_factors hb] at hfalse
  have htrue := cofactor_window h3b (hb_def ▸ ha) (hd _ hproper)
  rw [htrue] at hfalse
  contradiction

end OddWeirdExponent21


theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1.H1
  intro n hn ho ha hd _h3 hc h5 h7 hex
  exact (OddWeirdExponent21.no_abundant_case n hn ho ha hd hc h5 h7 hex).elim
