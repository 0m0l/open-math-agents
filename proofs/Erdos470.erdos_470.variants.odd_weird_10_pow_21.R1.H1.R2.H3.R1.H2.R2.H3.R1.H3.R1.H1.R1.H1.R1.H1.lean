import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic

/-!
# Representing an abundance excess by sums of distinct divisors

A small base interval is checked from explicit divisor subsets. Greedy
extension by further distinct divisors widens the interval. Two blocks
of scaled subsets propagate it to products of the base with two primes.
-/

namespace OMA.WeirdAbundanceIntervals

open Finset Nat

private def sumsTo (S : Finset ℕ) (n : ℕ) : Prop := ∃ T : Finset ℕ, T ⊆ S ∧ ∑ t ∈ T, t = n

private def covers (S : Finset ℕ) (lo hi : ℕ) : Prop := ∀ n : ℕ, lo ≤ n → n ≤ hi → sumsTo S n

private theorem sumsTo_mono {S T : Finset ℕ} (inclusion : S ⊆ T) {n : ℕ} :
    sumsTo S n → sumsTo T n := by
  rintro ⟨R, subset, equal⟩
  exact ⟨R, subset.trans inclusion, equal⟩

private theorem add_divisor {S : Finset ℕ} {lo hi d : ℕ}
    (coverage : covers S lo hi) (fresh : d ∉ S) (fits : lo + d ≤ hi + 1) :
    covers (insert d S) lo (hi + d) := by
  intro n hnlo hnhi
  by_cases hn : n ≤ hi
  · exact sumsTo_mono (subset_insert _ _) (coverage n hnlo hn)
  obtain ⟨R, subset, sum⟩ := coverage (n - d) (by omega) (by omega)
  have disjoint : d ∉ R := fun h => fresh (subset h)
  refine ⟨insert d R, insert_subset_insert _ subset, ?_⟩
  rw [sum_insert disjoint, sum]
  omega

private def validExtension (lo : ℕ) : Finset ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | S, hi, d :: ds => decide (d ∉ S) && decide (lo + d ≤ hi + 1) &&
      validExtension lo (insert d S) (hi + d) ds

private theorem extend_list {lo : ℕ} (S : Finset ℕ) (hi : ℕ) (ds : List ℕ)
    (coverage : covers S lo hi) (steps : validExtension lo S hi ds) :
    covers (ds.toFinset ∪ S) lo (hi + ds.sum) := by
  induction ds generalizing S hi with
  | nil => simpa using coverage
  | cons d ds ih =>
    simp only [validExtension, Bool.and_eq_true, decide_eq_true_eq] at steps
    have reach := ih (insert d S) (hi + d) (add_divisor coverage steps.1.1 steps.1.2) steps.2
    have support : ds.toFinset ∪ insert d S = (d :: ds).toFinset ∪ S := by
      ext x
      simp [or_comm]
    rw [support] at reach
    simpa [List.sum_cons, Nat.add_assoc] using reach

private theorem combine_scaled {S : Finset ℕ} {p a b : ℕ} (positive : 0 < p)
    (fresh : ∀ d ∈ S, ¬ p ∣ d) (left : sumsTo S a) (right : sumsTo S b) :
    sumsTo (S ∪ S.image (p * ·)) (a + p * b) := by
  obtain ⟨A, hA, sA⟩ := left
  obtain ⟨B, hB, sB⟩ := right
  have disj : Disjoint A (B.image (p * ·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro d hd hscaled
    obtain ⟨x, _, rfl⟩ := mem_image.mp hscaled
    exact fresh _ (hA hd) (dvd_mul_right _ _)
  refine ⟨A ∪ B.image (p * ·), union_subset (hA.trans subset_union_left)
    ((image_subset_image hB).trans subset_union_right), ?_⟩
  rw [sum_union disj, sA, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left positive h),
    ← Finset.mul_sum, sB]

private theorem scale_interval {S : Finset ℕ} {lo hi p : ℕ}
    (positive : 0 < p) (notFactor : ∀ d ∈ S, ¬p ∣ d) (old : covers S lo hi)
    (initialBridge : lo + p * lo ≤ hi + 1) (bridges : lo + p - 1 ≤ hi) :
    covers (S ∪ S.image (p * ·)) lo (hi + p * hi) := by
  intro n lower upper
  by_cases isSmall : n ≤ hi
  · exact sumsTo_mono subset_union_left (old n lower isSmall)
  let q := (n - lo) / p
  have qLo : lo ≤ q := (Nat.le_div_iff_mul_le positive).mpr (by
    rw [Nat.mul_comm]
    omega)
  by_cases isWithin : q ≤ hi
  · let r := (n - lo) % p
    have rem := Nat.mod_lt (n - lo) positive
    have total := Nat.mod_add_div (n - lo) p
    change r + p * q = n - lo at total
    have remHi : lo + r ≤ hi := by
      change r < p at rem
      omega
    obtain ⟨T, incl, sum⟩ := combine_scaled positive notFactor
      (old (lo + r) (by omega) remHi) (old q qLo isWithin)
    exact ⟨T, incl, by omega⟩
  · have prod : p * hi ≤ n - lo := by
      have qLarge : hi ≤ q := by omega
      have leMul := (Nat.le_div_iff_mul_le positive).mp qLarge
      simpa [Nat.mul_comm] using leMul
    have loHi : lo ≤ hi := by omega
    obtain ⟨T, incl, sum⟩ := combine_scaled positive notFactor
      (old (n - p * hi) (by omega) (by omega)) (old hi loHi le_rfl)
    exact ⟨T, incl, by omega⟩

private def base : ℕ := 3 * 5 ^ 4 * 7 * 23 ^ 2 * 211

private def seeds : List ℕ := [1, 3, 5, 7, 15, 21, 23, 25, 35, 69]

private def moreDivisors : List ℕ := [
  75, 105, 115, 125, 161, 175, 211, 345, 375, 483,
  525, 529, 575, 625, 633, 805, 875, 1055, 1477, 1587,
  1725, 1875, 2415, 2625, 2645, 2875, 3165, 3703, 4025, 4375,
  4431, 4853, 5275, 7385, 7935, 8625, 11109, 12075, 13125, 13225,
  14375, 14559, 15825, 18515, 20125, 22155, 24265, 26375, 33971, 36925,
  39675, 43125, 55545, 60375, 66125, 72795, 79125, 92575, 100625, 101913,
  110775, 111619, 121325, 131875, 169855, 184625, 198375, 277725, 301875, 330625,
  334857, 363975, 395625, 462875, 509565, 553875, 558095, 606625, 781333, 849275,
  923125, 991875, 1388625, 1674285, 1819875, 2314375, 2343999, 2547825, 2769375, 2790475,
  3033125, 3906665, 4246375, 6943125
]

private def baseSet : Finset ℕ := moreDivisors.toFinset ∪ seeds.toFinset

private def subsetSums : List ℕ → List ℕ
  | [] => [0]
  | d :: ds => let old := subsetSums ds; old ++ old.map (d + ·)

private theorem realize {n : ℕ} (S : List ℕ) (distinct : S.Nodup) (inList : n ∈ subsetSums S) :
    sumsTo S.toFinset n := by
  induction S generalizing n with
  | nil =>
    simp [subsetSums] at inList
    exact ⟨∅, empty_subset _, by simp [inList]⟩
  | cons d ds ih =>
    simp only [subsetSums, List.mem_append] at inList
    have hd := List.nodup_cons.mp distinct
    rcases inList with old | new
    · exact sumsTo_mono (by simp [List.toFinset_cons]) (ih hd.2 old)
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp new
      obtain ⟨T, incl, sum⟩ := ih hd.2 hk
      have fresh : d ∉ T := fun ht => hd.1 (List.mem_toFinset.mp (incl ht))
      refine ⟨insert d T, ?_, by rw [sum_insert fresh, sum]⟩
      simpa only [List.toFinset_cons] using insert_subset_insert d incl

private theorem seeds_cover : covers seeds.toFinset 18 186 := by
  intro n lo hi
  have checked : ((List.range' 18 169).all (fun k => (subsetSums seeds).contains k)) = true := by decide +kernel
  apply realize seeds (by decide +kernel)
  have spot : n ∈ List.range' 18 169 := List.mem_range'.mpr ⟨n - 18, by omega, by omega⟩
  exact List.contains_iff_mem.mp (List.all_eq_true.mp checked n spot)

private theorem base_cover : covers baseSet 18 46115374 :=
  extend_list seeds.toFinset 186 moreDivisors seeds_cover (by decide +kernel)

private theorem base_proper : baseSet ⊆ Nat.properDivisors base := by
  have checked : ((moreDivisors ++ seeds).all (fun d => decide (d ∣ base ∧ d < base))) = true := by decide +kernel
  intro d hd
  have member : d ∈ moreDivisors ++ seeds := by simpa [baseSet] using hd
  exact Nat.mem_properDivisors.mpr (of_decide_eq_true (List.all_eq_true.mp checked d member))

private def scaled (S : Finset ℕ) (p : ℕ) : Finset ℕ := S ∪ S.image (p * ·)

private theorem scaled_proper {S : Finset ℕ} {n p : ℕ} (subset : S ⊆ n.properDivisors)
    (positive : 0 < p) : scaled S p ⊆ (n * p).properDivisors := by
  intro d hd
  rcases mem_union.mp hd with old | new
  · obtain ⟨dvd, less⟩ := Nat.mem_properDivisors.mp (subset old)
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans (dvd_mul_right _ _),
      less.trans_le (Nat.le_mul_of_pos_right _ positive)⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.mp new
    obtain ⟨dvd, less⟩ := Nat.mem_properDivisors.mp (subset he)
    refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
    · simpa only [Nat.mul_comm] using Nat.mul_dvd_mul_left p dvd
    · simpa only [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left less positive

private theorem no_large_factor {p : ℕ} (prime : Nat.Prime p) (large : 211 < p) : ¬ p ∣ base := by
  have forbid (a : ℕ) (ha : 0 < a) (small : a ≤ 211) : ¬ p ∣ a :=
    Nat.not_dvd_of_pos_of_lt ha (small.trans_lt large)
  have noFive : ¬ p ∣ 5 ^ 4 := fun d => forbid 5 (by decide) (by decide) (prime.dvd_of_dvd_pow d)
  have noTwentyThree : ¬ p ∣ 23 ^ 2 := fun d => forbid 23 (by decide) (by decide) (prime.dvd_of_dvd_pow d)
  simp only [base, prime.dvd_mul, noFive, noTwentyThree, forbid 3 (by decide) (by decide),
    forbid 7 (by decide) (by decide), forbid 211 (by decide) (by decide), or_false, not_false_eq_true]

open scoped ArithmeticFunction.sigma
open ArithmeticFunction

set_option maxRecDepth 8192 in
private theorem small_sigma : σ 1 base = 2929962112 := by
  have sig (p e : ℕ) (prime : p.Prime) := sigma_one_apply_prime_pow (i := e) prime
  rw [base, isMultiplicative_sigma.map_mul_of_coprime (by decide : (3 * 5^4 * 7 * 23^2).Coprime 211),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3 * 5^4 * 7).Coprime (23^2)),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3 * 5^4).Coprime 7),
    isMultiplicative_sigma.map_mul_of_coprime (by decide : (3 : ℕ).Coprime (5^4))]
  have t3 : σ 1 3 = 4 := by simpa [Finset.sum_range_succ] using sig 3 1 (by decide)
  have t5 : σ 1 (5 ^ 4) = 781 := by simpa [Finset.sum_range_succ] using sig 5 4 (by decide)
  have t7 : σ 1 7 = 8 := by simpa [Finset.sum_range_succ] using sig 7 1 (by decide)
  have t23 : σ 1 (23 ^ 2) = 553 := by simpa [Finset.sum_range_succ] using sig 23 2 (by decide)
  have t211 : σ 1 211 = 212 := by simpa [Finset.sum_range_succ] using sig 211 1 (by decide)
  rw [t3, t5, t7, t23, t211]
  decide

private theorem sigma_prime {p : ℕ} (prime : p.Prime) : σ 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) prime

private theorem sigma_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pLarge : 211 < p) (pq : p < q) : σ 1 (base * p * q) = 2929962112 * (p + 1) * (q + 1) := by
  have pBase : base.Coprime p := ((hp.coprime_iff_not_dvd).mpr (no_large_factor hp pLarge)).symm
  have qBase : base.Coprime q := ((hq.coprime_iff_not_dvd).mpr (no_large_factor hq (by omega))).symm
  have pCq : p.Coprime q := (hp.coprime_iff_not_dvd).mpr (fun divides => pq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp divides))
  rw [isMultiplicative_sigma.map_mul_of_coprime (qBase.mul_left pCq),
    isMultiplicative_sigma.map_mul_of_coprime pBase, small_sigma, sigma_prime hp, sigma_prime hq]

private theorem excess_ne_fourteen {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pLarge : 3 < p) (qLarge : 3 < q)
    (equation : 14 + 2 * (base * p * q) = 2929962112 * (p + 1) * (q + 1)) : False := by
  have noThree {r : ℕ} (hr : r.Prime) (large : 3 < r) : r % 3 ≠ 0 := by
    intro zero
    exact large.ne ((Nat.prime_dvd_prime_iff_eq (by decide : (3 : ℕ).Prime) hr).mp (Nat.dvd_of_mod_eq_zero zero))
  have values {r : ℕ} (prime : r.Prime) (large : 3 < r) :
      (r : ZMod 3) = 1 ∨ (r : ZMod 3) = 2 := by
    have no := noThree prime large
    have room := Nat.mod_lt r (by decide : 0 < (3 : ℕ))
    have residue : r % 3 = 1 ∨ r % 3 = 2 := by omega
    rcases residue with left | right
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff' r 1 3).mpr left)
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff' r 2 3).mpr right)
  have reduced := congrArg (fun n : ℕ => (n : ZMod 3)) equation
  push_cast at reduced
  have baseZero : (base : ZMod 3) = 0 := by decide +kernel
  rw [baseZero] at reduced
  rcases values hp pLarge with a | a <;> rcases values hq qLarge with b | b <;>
    rw [a,b] at reduced <;> exact (by decide +kernel : ¬ _) reduced

private theorem upper_excess {p q D : ℕ} (hp : 1000 ≤ p) (hq : 1000 ≤ q)
    (eq : D + 2 * (base * p * q) = 2929962112 * (p + 1) * (q + 1)) : D ≤ 46115374 * (p * q) := by
  change D + 2 * (1464999375 * p * q) = 2929962112 * (p + 1) * (q + 1) at eq
  have ex : D + 2929998750 * (p * q) = 2929962112 * (p * q) + 2929962112 * (p + q + 1) := by
    linear_combination eq
  have bound : D ≤ 2929962112 * (p + q + 1) := by omega
  have hpq₁ : 1000 * p ≤ p * q := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hq
  have hpq₂ : 1000 * q ≤ p * q := Nat.mul_le_mul_right q hp
  have hpq₃ : 1000 ≤ p * q := by omega
  calc
    D ≤ 2929962112 * (p + q + 1) := bound
    _ ≤ (46115374 * 333) * (p + q + 1) := Nat.mul_le_mul_right _ (by decide)
    _ = 46115374 * (333 * (p + q + 1)) := by ring
    _ ≤ 46115374 * (p * q) := Nat.mul_le_mul_left _ (by omega)

/-- All abundant products of the fixed base with two such primes are pseudoperfect. -/
theorem not_weird_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lower : 87293 ≤ p) (pq : p < q) (size : base * p * q < 10 ^ 21) :
    ¬ (base * p * q).Weird := by
  let n := base * p * q
  have npos : 0 < n := Nat.mul_pos (Nat.mul_pos (by decide : 0 < base) hp.pos) hq.pos
  have pBound : p < 1000000 := by
    by_contra! pLarge
    have bound : base * 1000000 * 1000000 ≤ n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ pLarge) (pLarge.trans pq.le)
    exact (not_le_of_gt size) ((by decide : 10^21 ≤ base * 1000000 * 1000000).trans bound)
  have qBound : q < 10000000 := by
    by_contra! qLarge
    have bound : base * 87293 * 10000000 ≤ n := Nat.mul_le_mul (Nat.mul_le_mul_left _ lower) qLarge
    exact (not_le_of_gt size) ((by decide : 10^21 ≤ base * 87293 * 10000000).trans bound)
  have pFactor : ¬ p ∣ base := no_large_factor hp (by omega)
  have qFactor : ¬ q ∣ base * p := fun h => (hq.dvd_mul.mp h).elim
    (no_large_factor hq (by omega)) (Nat.not_dvd_of_pos_of_lt hp.pos pq)
  intro weird
  let D := (∑ d ∈ n.properDivisors, d) - n
  have abundant : n < ∑ d ∈ n.properDivisors, d := weird.1
  have Dpos : 0 < D := Nat.sub_pos_of_lt abundant
  have Dsum : D + n = ∑ d ∈ n.properDivisors, d := Nat.sub_add_cancel abundant.le
  have allSum : (∑ d ∈ n.properDivisors, d) + n = 2929962112 * (p + 1) * (q + 1) := by
    rw [← Nat.sum_divisors_eq_sum_properDivisors_add_self, ← sigma_one_apply]
    exact sigma_product hp hq (by omega) pq
  have equation : D + 2 * n = 2929962112 * (p + 1) * (q + 1) := by omega
  have dividesN : 14 ∣ 2 * n := by
    change 14 ∣ 2 * (base * p * q)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact ((by decide : 14 ∣ 2 * base).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have dividesD : 14 ∣ D := by
    apply (Nat.dvd_add_iff_left dividesN).mpr
    rw [equation]
    exact ((by decide : 14 ∣ 2929962112).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have not14 : D ≠ 14 := fun h => excess_ne_fourteen hp hq (by omega) (by omega) (h ▸ equation)
  have Dlo : 18 ≤ D := by
    obtain ⟨k, hk⟩ := dividesD
    omega
  have Dhi := upper_excess (p := p) (q := q) (by omega) (by omega) equation
  have firstProper := scaled_proper (S := baseSet) (p := p) base_proper hp.pos
  have finalProper := scaled_proper (S := scaled baseSet p) (p := q) firstProper hq.pos
  have firstCover : covers (scaled baseSet p) 18 (46115374 + p * 46115374) := by
    apply scale_interval hp.pos (fun d hd h => pFactor (h.trans (Nat.mem_properDivisors.mp (base_proper hd)).1)) base_cover
    · omega
    · omega
  have secondCover : covers (scaled (scaled baseSet p) q) 18
      (46115374 + p * 46115374 + q * (46115374 + p * 46115374)) := by
    have supported : 10 * 46115374 ≤ p * 46115374 := Nat.mul_le_mul_right _ (by omega)
    apply scale_interval hq.pos (fun d hd h => qFactor (h.trans (Nat.mem_properDivisors.mp (firstProper hd)).1)) firstCover
    · omega
    · omega
  have largeEnough : 46115374 * (p * q) ≤
      46115374 + p * 46115374 + q * (46115374 + p * 46115374) := by
    calc
      46115374 * (p * q) = q * (p * 46115374) := by ring
      _ ≤ q * (46115374 + p * 46115374) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      _ ≤ _ := Nat.le_add_left _ _
  obtain ⟨T, inFinal, isExcess⟩ := secondCover D Dlo (Dhi.trans largeEnough)
  have proper : T ⊆ n.properDivisors := inFinal.trans finalProper
  have complement : (∑ d ∈ n.properDivisors \ T, d) + (∑ d ∈ T, d) = ∑ d ∈ n.properDivisors, d :=
    Finset.sum_sdiff proper
  exact weird.2 ⟨npos, n.properDivisors \ T, sdiff_subset, by omega⟩

private theorem force_exponents {p q e f : ℕ} (hp : 87293 ≤ p) (hq : 87293 ≤ q)
    (ee : 0 < e) (ff : 0 < f) (size : base * p ^ e * q ^ f < 10 ^ 21) : e = 1 ∧ f = 1 := by
  have p1 : 87293 ≤ p ^ e := hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ e by omega))
  have q1 : 87293 ≤ q ^ f := hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < q) (show 1 ≤ f by omega))
  constructor
  · by_contra! notOne
    have e2 : 2 ≤ e := by omega
    have p2 : 87293 ^ 2 ≤ p ^ e := (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) e2)
    have big := Nat.mul_le_mul (Nat.mul_le_mul_left base p2) q1
    exact (not_le_of_gt size) ((by decide : 10^21 ≤ base * 87293^2 * 87293).trans big)
  · by_contra! notOne
    have f2 : 2 ≤ f := by omega
    have q2 : 87293 ^ 2 ≤ q ^ f := (Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right (by omega) f2)
    have big := Nat.mul_le_mul (Nat.mul_le_mul_left base p1) q2
    exact (not_le_of_gt size) ((by decide : 10^21 ≤ base * 87293 * 87293^2).trans big)

private theorem fixed_list {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (given : List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs)
    (allExact : ∀ s ∈ slots, s.2.2 = true) : xs = slots.map (fun s => (s.1, s.2.1)) := by
  induction given with
  | nil => rfl
  | @cons s x ss xx h tail ih =>
    have hx : x = (s.1, s.2.1) := Prod.ext h.2.1.symm (h.2.2.2 (allExact s (by simp))).symm
    exact congrArg₂ List.cons hx (ih (fun y hy => allExact y (List.mem_cons_of_mem _ hy)))

private theorem two_entries {α : Type*} (ys : List α) (h : ys.length = 2) :
    ∃ a b, ys = [a,b] := by
  cases ys with
  | nil => simp at h
  | cons a rest =>
    cases rest with
    | nil => simp at h
    | cons b tail =>
      have zero : tail.length = 0 := by
        change tail.length + 1 + 1 = 2 at h
        omega
      have empty := List.length_eq_zero_iff.mp zero
      exact ⟨a,b,by rw [empty]⟩

end OMA.WeirdAbundanceIntervals

open OMA.WeirdAbundanceIntervals

/-- The arithmetic branch with fixed factors 3, 5⁴, 7, 23² and 211. -/
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro xs ys constraints _ value size weird _
  dsimp only [value] at size weird
  obtain ⟨given, flags, count⟩ := constraints
  have fixed : xs = [(3,1), (5,4), (7,1), (23,2), (211,1)] := by
    apply fixed_list given
    intro slot member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨⟨p,e⟩, ⟨q,f⟩, rfl⟩ := two_entries ys count
  simp only [List.foldr_cons, List.foldr_nil, and_true] at flags
  obtain ⟨pLarge, _, pPrime, _, ePos, qLarge, _, qPrime, _, fPos⟩ := flags
  have shape : ((xs ++ [(p,e),(q,f)]).map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod = base * p ^ e * q ^ f := by
    simp [fixed, base] <;> ring
  change ((xs ++ [(p,e),(q,f)]).map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod < 10 ^ 21 at size
  change (((xs ++ [(p,e),(q,f)]).map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod).Weird at weird
  rw [shape] at size weird
  obtain ⟨rfl, rfl⟩ := force_exponents pLarge (by omega) ePos fPos size
  exact not_weird_product pPrime qPrime pLarge (by omega) (by simpa using size) (by simpa using weird)
