import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Tauto

/-!
Reduce the ten-prime primitive abundant case with valuation one at three
to second primes five and seven.
Ordered prime lower bounds give upper bounds on abundancy, and the size
limit excludes two nearly extremal prefixes. The remaining fourth-prime
bounds take account of whether the second prime occurs just once. For
second prime eleven, three seed intervals and 27 exponent checks suffice.

The ordered-prime bound is adapted from the eight-prime reduction by
the Open Math Agents contributors.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped BigOperators

private def powerIndex (p e : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e

private def ceiling (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private theorem ceiling_nonneg {p : ℕ} (hp : 2 ≤ p) : 0 ≤ ceiling p := by
  have h : (1 : ℚ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  unfold ceiling
  exact div_nonneg (by positivity) (sub_nonneg.mpr h)

private theorem ceiling_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    ceiling q ≤ ceiling p := by
  have ppos : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  have qpos : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have pq : (p : ℚ) ≤ q := by exact_mod_cast hpq
  rw [ceiling, ceiling, div_le_div_iff₀ (sub_pos.mpr qpos) (sub_pos.mpr ppos)]
  nlinarith only [pq]

private theorem powerIndex_le_ceiling {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerIndex p e ≤ ceiling p := by
  have ppos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hone : (1 : ℚ) < p := by exact_mod_cast (by omega : 1 < p)
  rw [powerIndex, ceiling, div_le_div_iff₀ (pow_pos ppos _) (sub_pos.mpr hone),
    geom_sum_mul, pow_succ]
  nlinarith

private theorem powerIndex_nonneg (p e : ℕ) : 0 ≤ powerIndex p e := by
  unfold powerIndex
  positivity

private theorem tailIndex_nonneg (n : ℕ) (ps : List ℕ) :
    0 ≤ (ps.map fun p => powerIndex p (n.factorization p)).prod := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact powerIndex_nonneg _ _

private theorem tailBound (n : ℕ) {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps) :
    (ps.map fun p => powerIndex p (n.factorization p)).prod ≤ (bs.map ceiling).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_le_mul
      ((powerIndex_le_ceiling (hb.1.trans hb.2) _).trans (ceiling_antitone hb.1 hb.2))
      ih (tailIndex_nonneg n ps) (ceiling_nonneg hb.1)

private theorem sortedIndex {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex =
      ((n.primeFactors.sort).map fun p => powerIndex p (n.factorization p)).prod := by
  have castProduct : (n : ℚ) =
      ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
    simpa only [Nat.cast_prod, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ℚ)) (Nat.prod_primeFactors_pow_factorization hn)
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset,
    Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [powerIndex, mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, Finset.prod_div_distrib]
  rw [← castProduct]

private abbrev indexProd (n : ℕ) (ps : List ℕ) : ℚ :=
  (ps.map fun p => powerIndex p (n.factorization p)).prod

private theorem consIndexBound {n p : ℕ} {ps : List ℕ} {a b : ℚ}
    (ha : powerIndex p (n.factorization p) ≤ a) (hb : indexProd n ps ≤ b) :
    indexProd n (p :: ps) ≤ a * b :=
  mul_le_mul ha hb (tailIndex_nonneg n ps) ((powerIndex_nonneg _ _).trans ha)

/-- A sorted list that contains every eligible smaller prime gives lower bounds on a suffix. -/
private theorem smallestPrefix {bs ps : List ℕ}
    (hbs : bs.Pairwise (· < ·)) (hps : ps.Pairwise (· < ·))
    (htwo : ∀ b ∈ bs, 2 ≤ b)
    (hcomplete : ∀ p ∈ ps, ∀ b ∈ bs, p < b → p ∈ bs)
    (hlen : ps.length ≤ bs.length) :
    List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) (bs.take ps.length) ps := by
  induction ps generalizing bs with
  | nil => simp
  | cons p ps ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨hb, hbSort⟩ := List.pairwise_cons.mp hbs
      obtain ⟨hp, hpSort⟩ := List.pairwise_cons.mp hps
      have hbp : b ≤ p := by
        by_contra! hlt
        have hm := hcomplete p (by simp) b (by simp) hlt
        rcases List.mem_cons.mp hm with he | hm
        · omega
        · exact (not_lt_of_ge hlt.le) (hb p hm)
      rw [List.length_cons, List.take_succ_cons]
      refine .cons ⟨htwo b (by simp), hbp⟩ (ih hbSort hpSort ?_ ?_ ?_)
      · exact fun c hc => htwo c (List.mem_cons_of_mem _ hc)
      · intro p' hp' b' hb' hlt
        have hm := hcomplete p' (List.mem_cons_of_mem _ hp') b'
          (List.mem_cons_of_mem _ hb') hlt
        exact (List.mem_cons.mp hm).resolve_left (ne_of_gt (hbp.trans_lt (hp _ hp')))
      · simpa using hlen

private def boundedPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
    79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
    167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
    257, 263, 269, 271, 277]

private theorem boundedPrimes_eq :
    (List.range 280).filter (fun p => decide p.Prime) = boundedPrimes := by decide +kernel

private def primesFrom (lo : ℕ) : List ℕ :=
  boundedPrimes.filter (fun p => decide (lo ≤ p))

private theorem mem_primesFrom {lo p : ℕ} : p ∈ primesFrom lo ↔ p < 280 ∧ lo ≤ p ∧ p.Prime := by
  simp only [primesFrom, ← boundedPrimes_eq, List.mem_filter, List.mem_range, decide_eq_true_eq]
  tauto

private theorem lowerTail {lo : ℕ} {ps : List ℕ}
    (hps : ps.Pairwise (· < ·)) (hprime : ∀ p ∈ ps, p.Prime) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hlen : ps.length ≤ (primesFrom lo).length) :
    List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) ((primesFrom lo).take ps.length) ps := by
  have hsort : (primesFrom lo).Pairwise (· < ·) := by
    rw [primesFrom, ← boundedPrimes_eq]
    exact (List.pairwise_lt_range.filter _).filter _
  refine smallestPrefix hsort hps (fun b hb => (mem_primesFrom.mp hb).2.2.two_le) ?_ hlen
  exact fun p hp b hb hlt =>
    mem_primesFrom.mpr ⟨hlt.trans (mem_primesFrom.mp hb).1, hlo p hp, hprime p hp⟩

private theorem sortPairwise {n : ℕ} {ps : List ℕ} (h : n.primeFactors.sort = ps) :
    ps.Pairwise (· < ·) :=
  h ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)

private theorem sortMem {n p : ℕ} {ps : List ℕ} (h : n.primeFactors.sort = ps) (hp : p ∈ ps) :
    p ∈ n.primeFactors := by
  rw [← Finset.mem_sort (r := (· ≤ ·)), h]
  exact hp

private theorem tailPairwise {n : ℕ} {pre ps : List ℕ} (h : n.primeFactors.sort = pre ++ ps) :
    ps.Pairwise (· < ·) :=
  (List.pairwise_append.mp (sortPairwise h)).2.1

private theorem tailLength {n : ℕ} {pre ps : List ℕ} (hc : n.primeFactors.card = 10)
    (hs : n.primeFactors.sort = pre ++ ps) : ps.length = 10 - pre.length := by
  have hlen : n.primeFactors.sort.length = 10 := by simpa using hc
  rw [hs, List.length_append] at hlen
  omega

private abbrev TailTest (k lo : ℕ) (a : ℚ) : Prop :=
  k ≤ (primesFrom lo).length ∧ a * (((primesFrom lo).take k).map ceiling).prod ≤ 2

private theorem head_le {n p cap : ℕ} {pre ps : List ℕ} {idx : ℚ}
    (ha : n.Abundant) (hc : n.primeFactors.card = 10)
    (hs : n.primeFactors.sort = pre ++ (p :: ps)) (hpre : indexProd n pre ≤ idx)
    (htest : TailTest (10 - pre.length) (cap + 1) idx) : p ≤ cap := by
  by_contra! hgt
  have hpair := tailPairwise hs
  have hlen := tailLength hc hs
  have hlo : ∀ b ∈ p :: ps, cap + 1 ≤ b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact (Nat.succ_le_of_lt hgt).trans ((List.pairwise_cons.mp hpair).1 b hb).le
  have hrel := lowerTail hpair
    (fun b hb => Nat.prime_of_mem_primeFactors (sortMem hs (List.mem_append_right _ hb))) hlo
    (by rw [hlen]; exact htest.1)
  have hindex := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  rw [sortedIndex ha.pos.ne', hs, List.map_append, List.prod_append] at hindex
  have hbound := mul_le_mul hpre (tailBound n hrel)
    (tailIndex_nonneg n _) ((tailIndex_nonneg n _).trans hpre)
  rw [hlen] at hbound
  exact (not_le_of_gt (hindex.trans_le hbound)) htest.2

private theorem withHeadThree {n : ℕ} (ho : Odd n) (hn : n ≠ 0) (h3 : 3 ∣ n)
    (hc : n.primeFactors.card = 10) :
    ∃ q r s t ps, n.primeFactors.sort = [3, q, r, s, t] ++ ps := by
  have hlen : n.primeFactors.sort.length = 10 := by simpa using hc
  obtain ⟨p, l, hp, hl⟩ := List.length_eq_succ_iff.mp hlen
  have h3mem : 3 ∈ p :: l := by
    rw [hp, Finset.mem_sort]
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn⟩
  have hpmem := sortMem hp.symm (List.mem_cons_self (a := p) (l := l))
  have hp3 : 3 ≤ p := by
    have := (Nat.prime_of_mem_primeFactors hpmem).two_le
    obtain ⟨a, ha⟩ := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpmem)
    omega
  have hp_eq : p = 3 := by
    rcases List.mem_cons.mp h3mem with h | h
    · exact h.symm
    · exact False.elim ((not_lt_of_ge hp3) ((List.pairwise_cons.mp (sortPairwise hp.symm)).1 3 h))
  obtain ⟨q, l, hq, hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨r, l, hr, hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨s, l, hs, hl⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨t, ps, ht, _⟩ := List.length_eq_succ_iff.mp hl
  exact ⟨q, r, s, t, ps, by rw [← hp, hp_eq, ← hq, ← hr, ← hs, ← ht]; rfl⟩


private theorem valuation_pos {n p : ℕ} {l : List ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors.sort = l) (hp : p ∈ l) : 0 < n.factorization p := by
  have h := sortMem hs hp
  exact (Nat.prime_of_mem_primeFactors h).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors h)

private theorem prefix3 {n : ℕ} (h3 : n.factorization 3 = 1) :
    indexProd n [3] ≤ 4 / 3 := by
  change powerIndex 3 (n.factorization 3) * 1 ≤ 4 / 3
  rw [h3]
  decide +kernel

private theorem prefix3q {n q : ℕ} {u : ℚ} (h3 : n.factorization 3 = 1)
    (hq : powerIndex q (n.factorization q) ≤ u) : indexProd n [3, q] ≤ (4/3) * u := by
  apply consIndexBound _ (by simpa [indexProd] using hq)
  rw [h3]
  decide +kernel

private theorem prefix3qr {n q r : ℕ} {u : ℚ} (h3 : n.factorization 3 = 1)
    (hq : powerIndex q (n.factorization q) ≤ u) (hr : 2 ≤ r) :
    indexProd n [3, q, r] ≤ (4/3) * u * ceiling r := by
  rw [mul_assoc]
  apply consIndexBound _ (consIndexBound hq (by simpa [indexProd] using (powerIndex_le_ceiling hr
      (n.factorization r))))
  rw [h3]
  decide +kernel

private theorem sortedProduct {n : ℕ} {ps : List ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors.sort = ps) : (ps.map fun p => p ^ n.factorization p).prod = n := by
  have hh := Nat.prod_primeFactors_pow_factorization hn
  rw [← Finset.sort_toFinset (r := (· ≤ ·)) n.primeFactors,
    List.prod_toFinset _ (Finset.sort_nodup _ _), hs] at hh
  exact hh.symm

private theorem tailPowLower {n k : ℕ} {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps)
    (hpos : ∀ p ∈ ps, k ≤ n.factorization p) :
    (bs.map (· ^ k)).prod ≤ (ps.map fun p => p ^ n.factorization p).prod := by
  induction h with
  | nil => simp
  | @cons b p bs ps hb _ ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hb.2 _).trans
      (Nat.pow_le_pow_right (by omega) (hpos p (by simp))))
      (ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq)))

private abbrev SizeTest (q cap : ℕ) : Prop :=
  8 ≤ (primesFrom (q + 1)).length ∧
  10 ^ 21 ≤ 3 * (q ^ (cap + 1) * ((primesFrom (q + 1)).take 8).prod)

private theorem exponentCap {n q cap : ℕ} {ps : List ℕ}
    (ha : n.Abundant) (hsz : n < 10 ^ 21) (hc : n.primeFactors.card = 10)
    (hs : n.primeFactors.sort = [3, q] ++ ps) (h3 : n.factorization 3 = 1)
    (htest : SizeTest q cap) : n.factorization q ≤ cap := by
  have hn := ha.pos.ne'
  have hlen : ps.length = 8 := tailLength hc hs
  have hsRel := List.pairwise_append.mp (sortPairwise hs)
  have hrel := lowerTail hsRel.2.1
    (fun p hp => Nat.prime_of_mem_primeFactors (sortMem hs (List.mem_append_right _ hp)))
    (fun p hp => Nat.succ_le_of_lt (hsRel.2.2 q (by simp) p hp))
    (by rw [hlen]; exact htest.1)
  have htail := tailPowLower (k := 1) hrel
    (fun p hp => valuation_pos hn hs (List.mem_append_right _ hp))
  simp [hlen] at htail
  have hqp := Nat.prime_of_mem_primeFactors (sortMem hs (p := q) (by simp))
  have hprod : 3 * (q ^ n.factorization q * (ps.map fun p => p ^ n.factorization p).prod) = n := by
    simpa [h3] using sortedProduct hn hs
  by_contra! hv
  have hm := Nat.mul_le_mul_left 3
    (Nat.mul_le_mul (Nat.pow_le_pow_right hqp.pos (Nat.succ_le_of_lt hv)) htail)
  exact (not_le_of_gt hsz) (htest.2.trans (hm.trans_eq hprod))

private theorem powerIndex_one (p : ℕ) : powerIndex p 1 = (1 + (p : ℚ)) / p := by
  simp [powerIndex, Finset.sum_range_succ, add_comm]

private theorem powerIndex_one_antitone {b p : ℕ} (hb : 0 < b) (hbp : b ≤ p) :
    powerIndex p 1 ≤ powerIndex b 1 := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have hp' : (0 : ℚ) < p := by exact_mod_cast (hb.trans_le hbp)
  have hbp' : (b : ℚ) ≤ p := by exact_mod_cast hbp
  rw [powerIndex_one, powerIndex_one, div_le_div_iff₀ hp' hb']
  nlinarith only [hbp']

private def squarePenalty : ℚ := 3720 / 3721

private theorem squarePenalty_bound {b p : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (hb61 : b ≤ 61) :
    powerIndex p 1 ≤ squarePenalty * ceiling b := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hb1' : (1 : ℚ) < b := by exact_mod_cast (show 1 < b by omega)
  have hb61' : (b : ℚ) ≤ 61 := by exact_mod_cast hb61
  have hsq : (b : ℚ) * (b : ℚ) ≤ 61 * 61 :=
    mul_le_mul hb61' hb61' hb'.le (by decide)
  refine (powerIndex_one_antitone (by omega) hbp).trans ?_
  rw [powerIndex_one, ceiling, ← mul_div_assoc, div_le_div_iff₀ hb' (sub_pos.mpr hb1')]
  unfold squarePenalty
  nlinarith only [hsq]

private theorem tailBoundPenalty {n : ℕ} {bs ps : List ℕ}
    (h : List.Forall₂ (fun b p => 2 ≤ b ∧ b ≤ p) bs ps)
    (hbmax : ∀ b ∈ bs, b ≤ 61) (hsq : ∃ p ∈ ps, n.factorization p = 1) :
    indexProd n ps ≤ squarePenalty * (bs.map ceiling).prod := by
  induction h with
  | nil => simp at hsq
  | @cons b p bs ps hbp hrest ih =>
    obtain ⟨x, hx, hx1⟩ := hsq
    simp only [List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [← mul_assoc]
      refine consIndexBound ?_ (tailBound n hrest)
      rw [hx1]
      exact squarePenalty_bound hbp.1 hbp.2 (hbmax b (by simp))
    · rw [show squarePenalty * (ceiling b * (bs.map ceiling).prod) =
          ceiling b * (squarePenalty * (bs.map ceiling).prod) by ring]
      exact consIndexBound ((powerIndex_le_ceiling (hbp.1.trans hbp.2) _).trans
        (ceiling_antitone hbp.1 hbp.2))
        (ih (fun z hz => hbmax z (by simp [hz])) ⟨x, hx, hx1⟩)

-- If the third prime is at least 31, even one exponent one makes the index
-- too small. Squaring all eight tail primes instead exceeds the size limit.
private theorem five_third_lt31 {n r : ℕ} {ps : List ℕ}
    (ha : n.Abundant) (hsz : n < 10 ^ 21) (hc : n.primeFactors.card = 10)
    (h3 : n.factorization 3 = 1) (hs : n.primeFactors.sort = [3, 5] ++ (r :: ps)) :
    r < 31 := by
  by_contra! hr
  have hn := ha.pos.ne'
  have hsrel := List.pairwise_append.mp (sortPairwise hs)
  have hlen : (r :: ps).length = 8 := tailLength hc hs
  have hlow : ∀ p ∈ r :: ps, 31 ≤ p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr
    · exact hr.trans ((List.pairwise_cons.mp hsrel.2.1).1 p hp).le
  have hvalid : 8 ≤ (primesFrom 31).length := by decide +kernel
  have hrel := lowerTail hsrel.2.1
    (fun p hp => Nat.prime_of_mem_primeFactors (sortMem hs (List.mem_append_right _ hp)))
    hlow (by simpa only [hlen] using hvalid)
  rw [hlen] at hrel
  have hpos (p : ℕ) (hp : p ∈ r :: ps) : 0 < n.factorization p :=
    valuation_pos hn hs (List.mem_append_right _ hp)
  have hsq (p : ℕ) (hp : p ∈ r :: ps) : 2 ≤ n.factorization p := by
    by_contra! hp'
    have he : n.factorization p = 1 := by have := hpos p hp; omega
    have hmax : ∀ b ∈ (primesFrom 31).take 8, b ≤ 61 := by decide +kernel
    have hi := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
    rw [sortedIndex hn, hs, List.map_append, List.prod_append] at hi
    have hhead := prefix3q h3 (powerIndex_le_ceiling (by decide : 2 ≤ 5) (n.factorization 5))
    have hbound := mul_le_mul hhead (tailBoundPenalty hrel hmax ⟨p, hp, he⟩)
      (tailIndex_nonneg n _) ((tailIndex_nonneg n _).trans hhead)
    have hnum : (4/3 : ℚ) * ceiling 5 *
        (squarePenalty * (((primesFrom 31).take 8).map ceiling).prod) ≤ 2 := by decide +kernel
    exact (not_le_of_gt (hi.trans_le hbound)) hnum
  have hproduct := sortedProduct hn hs
  have hqpos : 0 < n.factorization 5 := valuation_pos hn hs (by simp)
  have hlarge : 10 ^ 21 ≤ 3 * (5 * (((primesFrom 31).take 8).map (· ^ 2)).prod) := by
    decide +kernel
  have hmul := Nat.mul_le_mul_left 3
    (Nat.mul_le_mul (Nat.le_self_pow hqpos.ne' 5) (tailPowLower hrel hsq))
  apply (not_le_of_gt hsz) (hlarge.trans _)
  exact hmul.trans_eq (by simpa [h3] using hproduct)

-- These tables are bounds on the fourth prime. A true flag means valuation one
-- at the second prime, so its exact abundancy index is used instead of its limit.
private def fourthCapFive (r : ℕ) (linear : Bool) : ℕ :=
  if linear then
    match r with
    | 7 => 83
    | 11 => 41
    | 13 => 37
    | 17 => 31
    | 19 => 29
    | 23 => 29
    | _ => 29
  else
    match r with
    | 7 => 229
    | 11 => 67
    | 13 => 53
    | 17 => 43
    | 19 => 41
    | _ => 37

private def fourthCapSeven (r : ℕ) (linear : Bool) : ℕ :=
  if linear then
    match r with
    | 11 => 29
    | 13 => 23
    | _ => 19
  else
    match r with
    | 11 => 31
    | 13 => 29
    | _ => 23

private def secondIndex (q : ℕ) (linear : Bool) : ℚ :=
  if linear then powerIndex q 1 else ceiling q

private theorem secondIndex_bound {n q : ℕ} (hq : 2 ≤ q) :
    powerIndex q (n.factorization q) ≤ secondIndex q (n.factorization q == 1) := by
  by_cases he : n.factorization q = 1
  · simp [he, secondIndex]
  · simpa [he, secondIndex] using powerIndex_le_ceiling hq (n.factorization q)

private theorem fourthFiveTest {r : ℕ} (hr : r ∈ [7, 11, 13, 17, 19, 23, 29])
    (linear : Bool) :
    TailTest 7 (fourthCapFive r linear + 1) ((4/3) * secondIndex 5 linear * ceiling r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases linear <;> decide +kernel

private theorem fourthSevenTest {r : ℕ} (hr : r ∈ [11, 13, 17, 19]) (linear : Bool) :
    TailTest 7 (fourthCapSeven r linear + 1) ((4/3) * secondIndex 7 linear * ceiling r) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> cases linear <;> decide +kernel

private theorem sortProductDvd {n : ℕ} {ps : List ℕ}
    (hs : n.primeFactors.sort = ps) : ps.prod ∣ n := by
  have h := Nat.prod_primeFactors_dvd n
  rw [← Finset.sort_toFinset (r := (· ≤ ·)) n.primeFactors,
    List.prod_toFinset _ (Finset.sort_nodup _ _), hs] at h
  simpa using h

private theorem primeProd_pos {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) :
    0 < ps.prod :=
  List.prod_pos_iff_forall_pos_nat.mpr fun p hm => (hp p hm).pos

private theorem primeProd_gt_one {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime)
    (hne : ps ≠ []) : 1 < ps.prod := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    exact (hp p (by simp)).one_lt.trans_le (Nat.le_mul_of_pos_right _ (primeProd_pos
      (fun q hq => hp q (List.mem_cons_of_mem _ hq))))

private theorem primeListSigma {ps : List ℕ} (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) : sigma 1 ps.prod = (ps.map (fun p => p + 1)).prod := by
  have h := (isMultiplicative_sigma (k := 1)).map_prod_of_prime ps.toFinset
    (fun p hm => hp p (List.mem_toFinset.mp hm))
  have hs : (∏ p ∈ ps.toFinset, p) = ps.prod := by
    simp [List.prod_toFinset _ hnd]
  rw [← hs, h, ← List.prod_toFinset _ hnd]
  apply Finset.prod_congr rfl
  intro p hm
  have hsp := sigma_one_apply_prime_pow (i := 1) (hp p (List.mem_toFinset.mp hm))
  simpa [Finset.sum_range_succ, add_comm] using hsp

private theorem primeListIndex {ps : List ℕ} (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, p.Prime) :
    ps.prod.abundancyIndex = (ps.map (fun p => powerIndex p 1)).prod := by
  rw [Nat.abundancyIndex, ← sigma_one_apply, primeListSigma hnd hp]
  clear hnd hp
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      powerIndex_one] at ih ⊢
    rw [mul_div_mul_comm, ih, add_comm (p : ℚ) 1]

private theorem deficientIndex {d : ℕ} (hp : 0 < d) (hd : d.Deficient) :
    d.abundancyIndex < 2 := by
  have hdq : (0 : ℚ) < d := by exact_mod_cast hp
  unfold Nat.abundancyIndex
  apply (div_lt_iff₀ hdq).mpr
  have hd' : (∑ a ∈ d.divisors, a) < 2 * d := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    exact Nat.add_lt_add_right hd d |>.trans_eq (by omega)
  exact_mod_cast hd'

-- A lower bound on the product of the squarefree indices of small primes.
private theorem linearIndexLower (ps : List ℕ) (x : ℚ) (hx : 0 ≤ x)
    (hp : ∀ p ∈ ps, 1 + x ≤ powerIndex p 1) :
    1 + (ps.length : ℚ) * x ≤ (ps.map (fun p => powerIndex p 1)).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hbase : 0 ≤ 1 + (ps.length : ℚ) * x := by positivity
    have hprod := mul_le_mul (hp p (by simp)) (ih (fun q hq => hp q (by simp [hq])))
      hbase (powerIndex_nonneg p 1)
    have hquad : 0 ≤ (ps.length : ℚ) * x * x := by positivity
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.prod_cons]
    nlinarith only [hprod, hquad]

-- With the squarefree prefix 1155 the index is 768/385. Adding the first
-- j+1 tail primes must still be deficient as long as one remains unused.
-- Since those primes are all at most ps[j], this forces ps[j] > 384*(j+1).
private theorem cut1155 {n : ℕ} {ps : List ℕ} {j : ℕ}
    (hn : 0 < n) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hs : n.primeFactors.sort = [3, 5, 7, 11] ++ ps)
    (hj : j < ps.length) (hrem : j + 1 < ps.length) :
    384 * (j + 1) < ps[j] := by
  let ys := ps.take (j + 1)
  let zs := ps.drop (j + 1)
  let small := [3, 5, 7, 11] ++ ys
  have hsplit : small ++ zs = n.primeFactors.sort := by
    rw [hs, show small = [3, 5, 7, 11] ++ ys from rfl, List.append_assoc]
    simp [ys, zs]
  have hrdvd := sortProductDvd hsplit.symm
  have hprime (p : ℕ) (h : p ∈ small ++ zs) : p.Prime :=
    Nat.prime_of_mem_primeFactors (sortMem hsplit.symm h)
  have hsmallP : ∀ p ∈ small, p.Prime := fun p hp => hprime p (List.mem_append_left _ hp)
  have hzs : zs ≠ [] := by
    intro hz
    have he := congrArg List.length hz
    simp [zs] at he
    omega
  have hzgt := primeProd_gt_one (fun p hp => hprime p (List.mem_append_right _ hp)) hzs
  have hsmpos := primeProd_pos hsmallP
  have hsmLt : small.prod < (small ++ zs).prod := calc
    small.prod = small.prod * 1 := (Nat.mul_one _).symm
    _ < small.prod * zs.prod := Nat.mul_lt_mul_of_pos_left hzgt hsmpos
    _ = (small ++ zs).prod := List.prod_append.symm
  have hd := hprim small.prod (Nat.mem_properDivisors.mpr
    ⟨(List.sublist_append_left small zs).prod_dvd_prod.trans hrdvd,
      hsmLt.trans_le (Nat.le_of_dvd hn hrdvd)⟩)
  have hnd := ((List.pairwise_append.mp (sortPairwise hsplit.symm)).1.imp Nat.ne_of_lt)
  have hdef := deficientIndex hsmpos hd
  rw [primeListIndex hnd hsmallP] at hdef
  change (List.map (fun p => powerIndex p 1) ([3, 5, 7, 11] ++ ys)).prod < 2 at hdef
  rw [List.map_append, List.prod_append] at hdef
  have hprefix : ([3, 5, 7, 11].map (fun (p : ℕ) => powerIndex p 1)).prod =
      (768/385 : ℚ) := by decide +kernel
  rw [hprefix] at hdef
  let K := ps[j]
  have hK : K.Prime :=
    Nat.prime_of_mem_primeFactors (sortMem hs (List.mem_append_right _ (List.getElem_mem hj)))
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK.pos
  have hp (p : ℕ) (hm : p ∈ ys) : 1 + 1 / (K : ℚ) ≤ powerIndex p 1 := by
    obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp hm
    have hle : i ≤ j := by have := (lt_min_iff.mp hi).1; omega
    have hps := tailPairwise hs
    have hpK : p ≤ K := by
      rw [← he]
      rcases hle.eq_or_lt with rfl | hil
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hps i j (by omega) hj hil).le
    have hpp : 0 < p := (hsmallP p (by exact List.mem_append_right _ hm)).pos
    have h := powerIndex_one_antitone hpp hpK
    rw [powerIndex_one, add_div, div_self hKq.ne'] at h
    simpa [add_comm] using h
  have hyl : ys.length = j + 1 := by simp [ys, Nat.min_eq_left (by omega : j + 1 ≤ ps.length)]
  have hlo := linearIndexLower ys (1 / (K : ℚ)) (by positivity) hp
  rw [hyl] at hlo
  have hx : (768/385 : ℚ) * (1 + ((j + 1 : ℕ) : ℚ) * (1 / (K : ℚ))) < 2 :=
    (mul_le_mul_of_nonneg_left hlo (by norm_num)).trans_lt hdef
  have heq : ((768/385 : ℚ) * (1 + ((j + 1 : ℕ) : ℚ) * (1 / (K : ℚ)))) * K =
      (768/385 : ℚ) * ((K : ℚ) + ((j + 1 : ℕ) : ℚ)) := by
    field_simp [hKq.ne']
  have hx' := mul_lt_mul_of_pos_right hx hKq
  rw [heq] at hx'
  have hcut : (384 : ℚ) * ((j + 1 : ℕ) : ℚ) < (K : ℚ) := by linarith only [hx']
  exact_mod_cast hcut

private theorem no1155 {n : ℕ} {ps : List ℕ}
    (ha : n.Abundant) (hsize : n < 10 ^ 21) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hc : n.primeFactors.card = 10) (hs : n.primeFactors.sort = [3, 5, 7, 11] ++ ps) :
    False := by
  have hl : ps.length = 6 := tailLength hc hs
  obtain ⟨p₁, ps₁, rfl, hl₁⟩ := List.length_eq_succ_iff.mp hl
  obtain ⟨p₂, ps₂, rfl, hl₂⟩ := List.length_eq_succ_iff.mp hl₁
  obtain ⟨p₃, ps₃, rfl, hl₃⟩ := List.length_eq_succ_iff.mp hl₂
  obtain ⟨p₄, ps₄, rfl, hl₄⟩ := List.length_eq_succ_iff.mp hl₃
  obtain ⟨p₅, ps₅, rfl, hl₅⟩ := List.length_eq_succ_iff.mp hl₄
  obtain ⟨p₆, ps₆, rfl, hl₆⟩ := List.length_eq_succ_iff.mp hl₅
  obtain rfl := List.length_eq_zero_iff.mp hl₆
  have h1 : 385 ≤ p₁ := cut1155 (j := 0) ha.pos hprim hs (by simp) (by simp)
  have h2 : 769 ≤ p₂ := cut1155 (j := 1) ha.pos hprim hs (by simp) (by simp)
  have h3 : 1153 ≤ p₃ := cut1155 (j := 2) ha.pos hprim hs (by simp) (by simp)
  have h4 : 1537 ≤ p₄ := cut1155 (j := 3) ha.pos hprim hs (by simp) (by simp)
  have h5 : 1921 ≤ p₅ := cut1155 (j := 4) ha.pos hprim hs (by simp) (by simp)
  have h56 := List.pairwise_iff_getElem.mp (tailPairwise hs) 4 5 (by simp) (by simp) (by decide)
  have h6 : 1921 ≤ p₆ := h5.trans h56.le
  have hlarge : 10 ^ 21 ≤ 1155 * (385 * (769 * (1153 * (1537 * (1921 * 1921))))) := by
    decide +kernel
  have hmul := Nat.mul_le_mul_left 1155 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2
    (Nat.mul_le_mul h3 (Nat.mul_le_mul h4 (Nat.mul_le_mul h5 h6)))))
  have hn := Nat.le_of_dvd ha.pos (sortProductDvd hs)
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hn
  exact (not_le_of_gt hsize) (hlarge.trans (hmul.trans hn))

-- The interval-growth and excess-checker lemmas are adapted from the
-- accepted eight-prime 11-branch proof by the Open Math Agents contributors.
namespace ElevenCertificate

open Finset ArithmeticFunction
open scoped BigOperators

private def LIMIT : ℕ := 10 ^ 21


lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

private def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]


lemma sigma_deficient {n d : ℕ} (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hd : d ∣ n) (hlt : d < n) : sigma 1 d < 2 * d := by
  have hdef := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma excess_lt_sigma_ordCompl3 {n : ℕ} (hn0 : n ≠ 0) (hk : 1 ≤ n.factorization 3)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set k := n.factorization 3
  set u := ordCompl[3] n
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hn_eq : n = 3 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hsu_pos : 0 < sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero hu0)) ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  have hcop : Nat.Coprime (3 ^ k) u := (Nat.coprime_ordCompl h3 hn0).pow_left k
  have hcop1 : Nat.Coprime (3 ^ (k - 1)) u := (Nat.coprime_ordCompl h3 hn0).pow_left (k - 1)
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_pdiv : m ∈ n.properDivisors := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig3 : sigma 1 (3 ^ k) = 1 + 3 * sigma 1 (3 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    rw [sigma_prime_pow_succ h3]
    ring
  have hsn : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 m := by
    rw [hsn, hsm, hsig3]; ring
  omega


-- Stage 2: subset-sum coverage.

private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

/-- Lift a covered divisor set `D` of `m` through `p^k` using an auxiliary `p`-free covered set `A`
dividing `m`. Every element stays a proper divisor of `m * p^k`, and the sum grows by at least `p^k`. -/
lemma covered_mul_extend {D A : Finset ℕ} {m p C S SA : ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA_dvd : ∀ a ∈ A, a ∣ m ∧ a < m ∧ ¬ p ∣ a) (hSA : ∑ a ∈ A, a = SA)
    (hcovA : Covered A C (SA - C)) (hstepA : (p + 2) * C ≤ SA + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * S ≤ SE ∧
      Covered E C (SE - C) := by
  intro k
  induction k with
  | zero =>
    exact ⟨D, S, by simpa using hD_dvd, hS, by simp, hcovD⟩
  | succ k ih =>
    obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ := ih
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact (hA_dvd _ hx).2.2 (dvd_mul_right p d)
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * SE := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hSA, hSE]
    have hSE_ge2C : 2 * C ≤ SE := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    refine ⟨A ∪ E.image (p * ·), SA + p * SE, ?_, hsum, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hd1, hd2, _⟩ := hA_dvd x hx
        refine ⟨dvd_mul_of_dvd_left hd1 _, ?_⟩
        exact lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_dvd d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · rw [pow_succ']
      calc p * p ^ k * S = p * (p ^ k * S) := by ring
        _ ≤ p * SE := Nat.mul_le_mul_left p hSE_ge
        _ ≤ SA + p * SE := Nat.le_add_left _ _
    · exact covered_mul_add hp.two_le hC hdisj hSA hSE hcovA hcovE hstepA hSE_ge2C

private def subsetMask : List ℕ → ℕ
  | [] => 1

  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

private def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

private def properDivsFromFactors (ps : List ℕ) (m : ℕ) : List ℕ :=
  let all := ps.foldl (fun acc p => acc.flatMap fun x => [x, x * p]) [1]
  insSort (all.filter (· < m))


-- Keep a greedy insertion ordering from the short interval found by the bitset.
-- This ordering lets us insert scaled divisors even when the two layers overlap.
private inductive Grow (P : Finset ℕ) : Finset ℕ → Prop
  | start : Grow P P
  | insert {D : Finset ℕ} {d : ℕ} : Grow P D → d ∉ D →
      132 + d ≤ (∑ x ∈ D, x) + 1 → Grow P (insert d D)

lemma Grow.covered {P D : Finset ℕ} (h : Grow P D)
    (hP : Covered P 66 ((∑ x ∈ P, x) - 66)) :
    Covered D 66 ((∑ x ∈ D, x) - 66) := by
  induction h with
  | start => exact hP
  | @insert D d hD hd hb ih =>
    rw [Finset.sum_insert hd, show d + (∑ x ∈ D, x) - 66 = (∑ x ∈ D, x) - 66 + d by omega]
    exact subsetSumIntervalInsert hd ih (by omega)

lemma checkGreedy_grow {P : Finset ℕ} :
    ∀ {rest : List ℕ} {D : Finset ℕ},
      checkGreedy 66 (∑ x ∈ D, x) rest = true →
      rest.Nodup → (∀ d ∈ rest, d ∉ D) → Grow P D → Grow P (D ∪ rest.toFinset)
  | [], _, _, _, _, h => by simpa using h
  | d :: rest, D, hchk, hnd, hdisj, h => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd : d ∉ D := hdisj d (by simp)
    have hnext : checkGreedy 66 (∑ x ∈ insert d D, x) rest = true := by
      simpa [Finset.sum_insert hd, Nat.add_comm] using hchk.2
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hm
    have hg := checkGreedy_grow hnext hnd' hdisj' (h.insert hd hchk.1)
    have heq : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x
      simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rwa [heq] at hg

private def baseNumber (s t : ℕ) : ℕ := 3 * 11 * 13 * s * t

private def baseDivs (s t : ℕ) : List ℕ :=
  properDivsFromFactors [3, 11, 13, s, t] (baseNumber s t)

private def checkBase (s t k : ℕ) : Bool :=
  let ds := baseDivs s t
  let pref := ds.take k
  let S := ds.sum
  strictlyInc ds &&
  ds.all (fun d => baseNumber s t % d == 0 && decide (d < baseNumber s t)) &&
  pref.all (fun d => decide (d ≤ 300)) &&
  decide (10000 ≤ S) &&
  decide (2 * baseNumber s t + 198 ≤ 3 * S) &&
  decide (132 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 66 (pref.sum - 66) &&
  checkGreedy 66 pref.sum (ds.drop k)

private def Extendable (P : Finset ℕ) (m : ℕ) : Prop :=

  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧ Grow P D ∧
    10000 ≤ ∑ d ∈ D, d ∧ 2 * m + 198 ≤ 3 * ∑ d ∈ D, d

lemma baseSeed {s t k : ℕ} (hchk : checkBase s t k = true) :
    ∃ P : Finset ℕ, (∀ d ∈ P, d ≤ 300) ∧
      Covered P 66 ((∑ d ∈ P, d) - 66) ∧ Extendable P (baseNumber s t) := by
  set ds := baseDivs s t with hds
  set pref := ds.take k with hpref
  set rest := ds.drop k with hrest
  simp only [checkBase, ← hds, ← hpref, ← hrest, Bool.and_eq_true, List.all_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsmall⟩, hsum⟩, hratio⟩, _⟩, hbits⟩, hgreedy⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop k ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hsumP : ∑ d ∈ pref.toFinset, d = pref.sum := by simpa using List.sum_toFinset id hpnd
  have hsumD : ∑ d ∈ ds.toFinset, d = ds.sum := by simpa using List.sum_toFinset id hnd
  refine ⟨pref.toFinset, fun d hd => hsmall d (List.mem_toFinset.mp hd), ?_, ds.toFinset,
    ?_, ?_, hsumD.symm ▸ hsum, hsumD.symm ▸ hratio⟩
  · rw [hsumP]
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  · intro d hd
    have h := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩
  · rw [← hsplit, List.toFinset_append]
    exact checkGreedy_grow (by rwa [hsumP]) hrnd hdisj .start

lemma scale_sum {D : Finset ℕ} {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ D.image (p * ·), d = p * ∑ d ∈ D, d := by
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h), Finset.mul_sum]

lemma grow_union_of_small {P D E : Finset ℕ} (hD : Grow P D)
    (hsmall : ∀ d ∈ E, 132 + d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E) := by
  induction E using Finset.induction_on with
  | empty => simpa using hD
  | @insert d E _ ih =>
    have hg := ih (fun x hx => hsmall x (Finset.mem_insert_of_mem hx))
    have hd := hsmall d (Finset.mem_insert_self d E)
    have hsum := Finset.sum_le_sum_of_subset (f := id) (Finset.subset_union_left (s₁ := D) (s₂ := E))
    change (∑ x ∈ D, x) ≤ ∑ x ∈ D ∪ E, x at hsum
    rw [Finset.union_insert]
    by_cases hm : d ∈ D ∪ E
    · simpa [Finset.insert_eq_of_mem hm] using hg
    · exact hg.insert hm (by omega)

lemma grow_union_image {P D E : Finset ℕ} {p : ℕ} (hp : 0 < p) (hD : Grow P D)
    (hE : Grow P E) (hsmall : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1) :
    Grow P (D ∪ E.image (p * ·)) := by
  induction hE with
  | start =>
    apply grow_union_of_small hD
    intro d hd
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
    exact hsmall x hx
  | @insert E d _ _ hstep ih =>
    rw [Finset.image_insert, Finset.union_insert]
    by_cases hd : p * d ∈ D ∪ E.image (p * ·)
    · simpa [Finset.insert_eq_of_mem hd] using ih
    · apply ih.insert hd
      have hsum := Finset.sum_le_sum_of_subset (f := id)
        (Finset.subset_union_right (s₁ := D) (s₂ := E.image (p * ·)))
      change (∑ x ∈ E.image (p * ·), x) ≤ ∑ x ∈ D ∪ E.image (p * ·), x at hsum
      rw [scale_sum hp] at hsum
      have hb := Nat.mul_le_mul_left p hstep
      linarith only [hb, hsum, hp]

lemma extend_once {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp23 : p ≤ 23)
    (hP : ∀ d ∈ P, d ≤ 300) (hm : Extendable P m) : Extendable P (m * p) := by
  obtain ⟨D, hD, hg, hS, hmass⟩ := hm
  have hs : ∀ d ∈ P, 132 + p * d ≤ (∑ x ∈ D, x) + 1 := by
    intro d hd
    have hpd := Nat.mul_le_mul hp23 (hP d hd)
    omega
  let E := D ∪ D.image (p * ·)
  have hSE0 := Finset.sum_le_sum_of_subset (f := id) (show D ⊆ E from Finset.subset_union_left)
  have hSE := Finset.sum_le_sum_of_subset (f := id)
    (show D.image (p * ·) ⊆ E from Finset.subset_union_right)
  change (∑ x ∈ D, x) ≤ ∑ x ∈ E, x at hSE0
  change (∑ x ∈ D.image (p * ·), x) ≤ ∑ x ∈ E, x at hSE
  rw [scale_sum hp] at hSE
  refine ⟨E, ?_, grow_union_image hp hg hg hs, hS.trans hSE0, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hd)
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_mul_of_dvd_left h1 _, h2.trans_le (Nat.le_mul_of_pos_right m hp)⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨h1, h2⟩ := Nat.mem_properDivisors.mp (hD hx)
      rw [mul_comm p x]
      exact Nat.mem_properDivisors.mpr
        ⟨mul_dvd_mul h1 dvd_rfl, Nat.mul_lt_mul_of_pos_right h2 hp⟩
  · have hpm := Nat.mul_le_mul_left p hmass
    nlinarith only [hpm, hSE, hp]

lemma extend_pow {P : Finset ℕ} {m p : ℕ} (hp : 0 < p) (hp23 : p ≤ 23)
    (hP : ∀ d ∈ P, d ≤ 300) (hm : Extendable P m) (k : ℕ) :
    Extendable P (m * p ^ k) := by
  induction k with
  | zero => simpa using hm
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact extend_once hp hp23 hP ih


private structure TailData (n m s a : ℕ) : Prop where
  prime : s.Prime
  exp : 1 ≤ a
  free : ¬ s ∣ m
  eq_mul : n = m * s ^ a
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma TailData.m_pos {n m s a : ℕ} (h : TailData n m s a) : 0 < m := by
  have hp := h.abundant.pos
  rw [h.eq_mul] at hp
  exact Nat.pos_of_mul_pos_right hp

lemma TailData.sigma_mul {n m s a d b : ℕ} (h : TailData n m s a) (hd : d ∣ m) :
    sigma 1 (d * s ^ b) = sigma 1 d * powSum s b := by
  have hc := h.prime.coprime_iff_not_dvd.mpr (fun hs => h.free (hs.trans hd))
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow_right b), powSum_eq_sigma h.prime]

lemma TailData.sigma_eq {n m s a : ℕ} (h : TailData n m s a) :
    sigma 1 n = sigma 1 m * powSum s a := by
  conv_lhs => rw [h.eq_mul]
  exact h.sigma_mul dvd_rfl

lemma TailData.eq_of_nondef {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ n) (hnd : 2 * d ≤ sigma 1 d) : d = n := by
  have hle := Nat.le_of_dvd h.abundant.pos hd
  by_contra hne
  exact (not_le_of_gt (sigma_deficient h.primitive hd (lt_of_le_of_ne hle hne))) hnd

lemma TailData.prefix_deficient {n m s a d : ℕ} (h : TailData n m s a)
    (hd : d ∣ m) : sigma 1 d < 2 * d := by
  have hpow : s ≤ s ^ a := by simpa using Nat.pow_le_pow_right h.prime.pos h.exp
  have hp := h.prime.two_le
  have hlt : m < n := by
    rw [h.eq_mul]
    have := Nat.mul_lt_mul_of_pos_left (show 1 < s ^ a by omega) h.m_pos
    simpa using this
  exact sigma_deficient h.primitive ((dvd_mul_of_dvd_left hd _).trans h.eq_mul.symm.dvd)
    ((Nat.le_of_dvd h.m_pos hd).trans_lt hlt)

lemma TailData.tail_ratio {n m s a : ℕ} (h : TailData n m s a) :
    2 * m * (s - 1) < sigma 1 m * s := by
  have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
  rw [← sigma_one_apply, h.sigma_eq] at hab
  rw [h.eq_mul] at hab
  have hpos : 0 < s - 1 := by have := h.prime.two_le; omega
  have hx := Nat.mul_lt_mul_of_pos_right hab hpos
  have hy := Nat.mul_le_mul_left (sigma 1 m) (sigma_prime_pow_mul_pred_lt h.prime a).le
  rw [← powSum_eq_sigma h.prime] at hy
  apply Nat.lt_of_mul_lt_mul_right (a := s ^ a)
  linarith only [hx, hy]

lemma TailData.tail_gap_lt {n m s a : ℕ} (h : TailData n m s a) :
    s * (2 * m - sigma 1 m) < 2 * m := by
  have hm := h.prefix_deficient (d := m) dvd_rfl
  have hs := h.prime.two_le
  have hh := h.tail_ratio
  zify [hm.le, show 1 ≤ s by omega] at hh ⊢
  linarith only [hh]


lemma sigma_list_prod {ps : List ℕ} (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (f : ℕ → ℕ) :
    sigma 1 ((ps.map fun p => p ^ f p).prod) = (ps.map fun p => sigma 1 (p ^ f p)).prod := by
  rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd]
  apply sigma_prod_coprime
  intro p hp q hq hne
  exact ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp))
    (hpr q (List.mem_toFinset.mp hq))).mpr hne).pow _ _

lemma pow_eq_one_mul {p e : ℕ} (h : 1 ≤ e) : p ^ e = p * p ^ (e - 1) := by
  conv_lhs => rw [show e = (e - 1) + 1 by omega]
  rw [pow_succ']


-- The numeric tests use a fixed prefix and ordered lower bounds for the unfixed primes.
private def oddNum : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => p * oddNum k (p + 2)

private def oddDen : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, p => (p - 1) * oddDen k (p + 2)

private def dead (k lo m T : ℕ) : Bool :=
  let N := oddNum k lo
  decide (LIMIT ≤ m * N) || decide (T * N ≤ 2 * m * oddDen k lo)

private def oddAtLeast (p : ℕ) : ℕ := if p % 2 = 0 then p + 1 else p

private def trial (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if p < d * d then true
    else if p % d = 0 then false
    else trial p fuel (d + 2)

private def sieveProduct : ℕ := 749417494676758388331264226535081599786496989276363517363454269937199368732678212673604332988336116135490825788665595769374375572699465130

private def isPrimeB (p : ℕ) : Bool :=
  if p < 349 then trial p 10 3
  else if p.gcd sieveProduct ≠ 1 then false
  else if p < 349 * 349 then true
  else trial p 10000 349

-- Only the returned coefficient is used. Its modular bound is checked anew.
private def modCoeff (Q T : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, a, b, u, v =>
    if b = 0 || 65 * v ≥ T then 0
    else if b * Q + 65 * v < T then v
    else
      let q := a / b
      let r := a % b
      if r = 0 then 0
      else modCoeff Q T fuel r (b % r) (u + q * v) (v + (b / r) * (u + q * v))

private def skipExcess (holes : List ℕ) (m T : ℕ) : Bool :=
  let g := (2 * m).gcd T
  if 66 ≤ g || holes.all (fun e => decide (e % g ≠ 0)) then true
  else if 30000000000 ≤ m then
    let Q := (LIMIT - 1) / m
    let v := modCoeff Q T 40 T (2 * m - T) 0 1
    decide (0 < v) && decide ((v * (2 * m) % T) * Q + 65 * v < T)
  else false

private def checkPowers (m T p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e =>
    let N := m * p ^ e
    let S := T * powSum p e
    if LIMIT ≤ N then true
    else if 2 * N ≤ S then decide (2 * N + 66 ≤ S)
    else checkPowers m T p fuel (e + 1)

private def checkLast (done : Bool) (lo m T : ℕ) : Bool :=
  let g := 2 * m - T
  let hi := min ((2 * m - 1) / g) ((LIMIT - 1) / m)
  if hi < lo then true
  else decide ((hi + 1) * 198 ≤ 2 * m) &&
    (if done then true else
      let p := (T - 1) / g
      let q := T / g + 1
      decide (66 ≤ g) &&
      (if p < lo || LIMIT ≤ m * p || 66 ≤ T - p * g then true else !isPrimeB p) &&
      (if q < lo || 2 * m ≤ q * g || LIMIT ≤ m * q * q then true
        else if !isPrimeB q then true else checkPowers m T q 20 2))

-- The power walk stops when its smallest suffix is too large or the prefix is nondeficient.
private def scanPow (test : ℕ → ℕ → Bool) (p m T reserve : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, P, S =>
    let M := m * P
    let R := T * S
    if LIMIT ≤ M * reserve || 2 * M ≤ R then true
    else test M R && scanPow test p m T reserve k (P * p) (S * p + 1)

private def walkOdd (prune test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | cnt + 1, lo =>
    if test lo then walkOdd prune test cnt (lo + 2) else prune lo

-- A balanced range walk keeps the certificate replay stack bounded.
private def scanOdd (prune test : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, cnt =>
    if prune lo then true
    else if cnt ≤ 24 then walkOdd prune test cnt lo
    else
      let mid := cnt / 2
      scanOdd prune test fuel lo mid && scanOdd prune test fuel (lo + 2 * mid) (cnt - mid)

private def sizeCovered : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, lo, m =>
    let b := (2 * m) / 198
    decide (2 ≤ b) && decide (LIMIT ≤ m * oddNum (k + 1) b) &&
      sizeCovered k (lo + 2) (m * lo)

private def coverAhead (k lo m T : ℕ) : Bool :=
  let b := (2 * m) / 198
  decide (2 ≤ b) && dead k b m T && sizeCovered (k - 1) (lo + 2) (m * lo)

private def scanCap (k m T : ℕ) : ℕ :=
  let b := 2 * m * k / (2 * m - T) + 2
  if dead k b m T then b else (LIMIT - 1) / m

private def checkTail (holes : List ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → Bool
  | 0, done, _, _, _ => done
  | 1, done, lo, m, T =>
    if 2 * m ≤ T || dead 1 lo m T then true
    else if done && decide (400000000000 ≤ m) then true
    else checkLast done lo m T
  | k + 2, done, lo, m, T =>
    if 2 * m ≤ T then true
    else
      let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
      if dead (k + 2) first m T then true
      else
        let enough := done || skipExcess holes m T
        if enough && (decide (400000000000 ≤ m) || coverAhead (k + 2) first m T) then true
        else
          let upper := scanCap (k + 2) m T
          scanOdd (fun p => dead (k + 2) p m T)
            (fun p => if !isPrimeB p then true else
              decide ((p + 1) * 198 ≤ 2 * m) &&
              scanPow (checkTail holes (k + 1) enough (p + 2)) p m T
                (oddNum (k + 1) (p + 2)) 20 p (p + 1))
            64 first ((upper - first) / 2 + 1)

-- Only these small excesses lack a subset-sum witness in the indicated core.
lemma checkPowers_sound {n m s a b fuel : ℕ} (h : TailData n m s a)
    (hn : n < LIMIT) (hba : b ≤ a) (hc : checkPowers m (sigma 1 m) s fuel b = true) :
    66 ≤ sigma 1 n - 2 * n := by
  induction fuel generalizing b with
  | zero => simp [checkPowers] at hc
  | succ fuel ih =>
    have hdiv : m * s ^ b ∣ n := by rw [h.eq_mul]; exact mul_dvd_mul_left _ (pow_dvd_pow s hba)
    have hN := Nat.le_of_dvd h.abundant.pos hdiv
    have hS : sigma 1 (m * s ^ b) = sigma 1 m * powSum s b := h.sigma_mul dvd_rfl
    rw [checkPowers, if_neg (show ¬ LIMIT ≤ m * s ^ b by omega)] at hc
    by_cases hnd : 2 * (m * s ^ b) ≤ sigma 1 m * powSum s b
    · rw [if_pos hnd] at hc
      have hsame := h.eq_of_nondef hdiv (by rwa [hS])
      simp only [decide_eq_true_eq] at hc
      rw [← hsame, hS]
      omega
    · rw [if_neg hnd] at hc
      apply ih _ hc
      by_contra! hlt
      have he : b = a := by omega
      subst b
      have hab := Nat.abundant_iff_sum_divisors.mp h.abundant
      rw [← sigma_one_apply, h.sigma_eq, h.eq_mul] at hab
      omega


private def Dense (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
    2 * m + 198 ≤ 3 * ∑ d ∈ D, d ∧
    Covered D 66 ((∑ d ∈ D, d) - 66)

lemma Extendable.dense {P : Finset ℕ} {m : ℕ} (h : Extendable P m)
    (hP : Covered P 66 ((∑ d ∈ P, d) - 66)) : Dense m := by
  obtain ⟨D, hD, hGrow, _, hmass⟩ := h
  exact ⟨D, hD, hmass, hGrow.covered hP⟩

private lemma dense_arith {m p S : ℕ} (hstep : (p + 1) * 198 ≤ 2 * m)
    (hmass : 2 * m + 198 ≤ 3 * S) :
    (p + 2) * 66 ≤ S + 1 ∧ 2 * 66 ≤ S := by
  have h : 3 * ((p + 2) * 66) ≤ 3 * S := calc
    3 * ((p + 2) * 66) = (p + 1) * 198 + 198 := by ring
    _ ≤ 2 * m + 198 := Nat.add_le_add_right hstep _
    _ ≤ _ := hmass
  have hS := Nat.le_of_mul_le_mul_left h (by decide : 0 < 3)
  exact ⟨hS.trans (Nat.le_succ _), (Nat.mul_le_mul_right 66 (Nat.le_add_left 2 p)).trans hS⟩

lemma Dense.liftPow {m p e : ℕ} (hm : Dense m) (hp : p.Prime)
    (hfree : ¬ p ∣ m) (hstep : (p + 1) * 198 ≤ 2 * m) : Dense (m * p ^ e) := by
  obtain ⟨D, hD, hmass, hcov⟩ := hm
  let S := ∑ d ∈ D, d
  change 2 * m + 198 ≤ 3 * S at hmass
  obtain ⟨hstep', hS⟩ := dense_arith hstep hmass
  have hdvd : ∀ d ∈ D, d ∣ m ∧ d < m := fun _ hd => Nat.mem_properDivisors.mp (hD hd)
  have haux : ∀ d ∈ D, d ∣ m ∧ d < m ∧ ¬ p ∣ d := by
    intro d hd
    obtain ⟨h1, h2⟩ := hdvd d hd
    exact ⟨h1, h2, fun hh => hfree (hh.trans h1)⟩
  obtain ⟨E, T, hE, hsum, hT, hcover⟩ := covered_mul_extend
    (D := D) (A := D) (S := S) (SA := S) hp (by decide : 1 ≤ 66)
    hdvd rfl hcov hS haux rfl hcov hstep' e
  refine ⟨E, fun d hd => Nat.mem_properDivisors.mpr (hE d hd), ?_, by rwa [hsum]⟩
  rw [hsum]
  have hmul := Nat.mul_le_mul_left (p ^ e) (show 2 * m + 198 ≤ 3 * S from hmass)
  have hpos := Nat.one_le_pow e p hp.pos
  nlinarith only [hmul, hT, hpos]

private structure Problem (n : ℕ) : Prop where
  size : n < LIMIT
  abundant : n.Abundant
  primitive : ∀ d ∈ n.properDivisors, d.Deficient

lemma Problem.abund {n : ℕ} (h : Problem n) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp h.abundant

lemma Dense.toPseudo {n : ℕ} (hd : Dense n) (h : Problem n) (h3 : 1 ≤ n.factorization 3)
    (hex : 66 ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨D, hD, hmass, hcov⟩ := hd
  let u := ordCompl[3] n
  have heq : n = 3 ^ n.factorization 3 * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu : 0 < u := by
    have hn := h.abundant.pos
    rw [heq] at hn
    exact Nat.pos_of_mul_pos_left hn
  have hup : 3 ≤ 3 ^ n.factorization 3 := Nat.le_self_pow (by omega) 3
  have hge : 3 * u ≤ n := heq ▸ Nat.mul_le_mul_right u hup
  have hdef := sigma_deficient h.primitive (heq ▸ dvd_mul_left u (3 ^ n.factorization 3))
    (show u < n by omega)
  have hlt := excess_lt_sigma_ordCompl3 h.abundant.pos.ne' h3 h.primitive
  change sigma 1 n - 2 * n < sigma 1 u at hlt
  obtain ⟨E, hE, hsum⟩ := hcov _ hex (by omega)
  exact pseudoperfect_of_excess_subset h.abundant (hE.trans hD) hsum

private abbrev numProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => p ^ n.factorization p).prod
private abbrev sigProd (n : ℕ) (ps : List ℕ) : ℕ := (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod

private structure Rest (n m : ℕ) (ps : List ℕ) : Prop where
  sorted : ps.Pairwise (· < ·)
  prime : ∀ p ∈ ps, p.Prime
  odd : ∀ p ∈ ps, Odd p
  exp : ∀ p ∈ ps, 1 ≤ n.factorization p
  free : ∀ p ∈ ps, ¬ p ∣ m
  eq_mul : n = m * numProd n ps

lemma numProd_pos {n : ℕ} {ps : List ℕ} (hprime : ∀ p ∈ ps, Nat.Prime p) :
    0 < numProd n ps := by
  induction ps with
  | nil => simp [numProd]
  | cons p ps ih =>
    simp only [numProd, List.map_cons, List.prod_cons]
    exact Nat.mul_pos (pow_pos (hprime p (by simp)).pos _)
      (ih fun q hq => hprime q (by simp [hq]))

lemma Rest.m_pos {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n) : 0 < m := by
  have hh := P.abundant.pos
  rw [h.eq_mul] at hh
  exact Nat.pos_of_mul_pos_right hh

lemma Rest.m_dvd {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) : m ∣ n :=
  h.eq_mul ▸ dvd_mul_right m (numProd n ps)

lemma Rest.m_lt {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : m < n := by
  cases ps with
  | nil => exact (hne rfl).elim
  | cons p ps =>
    have hp := h.prime p (by simp)
    have he := h.exp p (by simp)
    have hpos : 0 < numProd n ps := numProd_pos (fun q hq => h.prime q (by simp [hq]))
    have htwo : 2 ≤ p ^ n.factorization p * numProd n ps :=
      (hp.two_le.trans (Nat.le_self_pow (by omega) p)).trans (Nat.le_mul_of_pos_right _ hpos)
    calc m < m * (p ^ n.factorization p * numProd n ps) := by
           simpa using Nat.mul_lt_mul_of_pos_left (show 1 < _ by omega) (h.m_pos P)
         _ = n := h.eq_mul.symm

lemma Rest.deficient {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) (P : Problem n)
    (hne : ps ≠ []) : sigma 1 m < 2 * m :=
  sigma_deficient P.primitive h.m_dvd (h.m_lt P hne)

lemma Rest.sigma_mul_head {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powSum p e := by
  have hp := h.prime p (by simp)
  have hcop := (hp.coprime_iff_not_dvd.mpr (h.free p (by simp))).symm.pow_right e
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, powSum_eq_sigma hp]

lemma Rest.push {n m p : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps)) :
    Rest n (m * p ^ n.factorization p) ps := by
  have hpair := List.pairwise_cons.mp h.sorted
  refine ⟨hpair.2, fun q hq => h.prime q (by simp [hq]), fun q hq => h.odd q (by simp [hq]),
    fun q hq => h.exp q (by simp [hq]), ?_, ?_⟩
  · intro q hq hd
    have hqP := h.prime q (by simp [hq])
    rcases hqP.dvd_mul.mp hd with hqm | hqp
    · exact h.free q (by simp [hq]) hqm
    · have he := (Nat.prime_dvd_prime_iff_eq hqP (h.prime p (by simp))).mp
        (hqP.dvd_of_dvd_pow hqp)
      exact (hpair.1 q hq).ne he.symm
  · simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using h.eq_mul

lemma Rest.sigma_eq {n m : ℕ} {ps : List ℕ} (h : Rest n m ps) :
    sigma 1 n = sigma 1 m * sigProd n ps := by
  have hnd := h.sorted.imp Nat.ne_of_lt
  have hc : m.Coprime (numProd n ps) := by
    change m.Coprime ((ps.map fun p => p ^ n.factorization p).prod)
    rw [← List.prod_toFinset _ hnd]
    apply Nat.Coprime.prod_right
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    exact (((h.prime p hmem).coprime_iff_not_dvd.mpr (h.free p hmem)).symm).pow_right _
  conv_lhs => rw [h.eq_mul]
  rw [isMultiplicative_sigma.map_mul_of_coprime hc]
  exact congrArg (sigma 1 m * ·) (sigma_list_prod hnd h.prime _)

lemma oddGap {p q : ℕ} (hp : Odd p) (hq : Odd q) (hlt : p < q) : p + 2 ≤ q := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  omega

lemma Rest.lower_next {n m p lo : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hlo : lo ≤ p) : ∀ q ∈ ps, lo + 2 ≤ q := by
  intro q hq
  have hpq := (List.pairwise_cons.mp h.sorted).1 q hq
  exact (Nat.add_le_add_right hlo _).trans (oddGap (h.odd p (by simp)) (h.odd q (by simp [hq])) hpq)

lemma Rest.tailBounds {n m lo : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (hlo0 : 1 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p) :
    oddNum ps.length lo ≤ numProd n ps ∧
      sigProd n ps * oddDen ps.length lo ≤ numProd n ps * oddNum ps.length lo := by
  induction ps generalizing lo m with
  | nil => simp [oddNum, oddDen, numProd, sigProd]
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle : lo ≤ p := hlo p (by simp)
    obtain ⟨hN, hR⟩ := ih h.push (by omega : 1 ≤ lo + 2) (h.lower_next hle)
    have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by have := h.exp p (by simp); omega) p
    have hratio := (sigma_prime_pow_mul_pred_lt hp (n.factorization p)).le
    have hpos : 0 < p - 1 := by have := hp.two_le; omega
    have hcross : p * (lo - 1) ≤ lo * (p - 1) := by
      zify [hlo0, show 1 ≤ p by omega]
      nlinarith only [show (lo : ℤ) ≤ p by exact_mod_cast hle]
    have hs : sigma 1 (p ^ n.factorization p) * (lo - 1) ≤ p ^ n.factorization p * lo := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc sigma 1 (p ^ n.factorization p) * (lo - 1) * (p - 1) =
          (sigma 1 (p ^ n.factorization p) * (p - 1)) * (lo - 1) := by ring
        _ ≤ (p ^ n.factorization p * p) * (lo - 1) := Nat.mul_le_mul_right _ hratio
        _ ≤ p ^ n.factorization p * lo * (p - 1) := by
          simpa only [mul_assoc] using Nat.mul_le_mul_left (p ^ n.factorization p) hcross
    refine ⟨Nat.mul_le_mul (hle.trans hpow) hN, ?_⟩
    simp only [List.length_cons, oddNum, oddDen]
    calc sigma 1 (p ^ n.factorization p) * sigProd n ps *
          ((lo - 1) * oddDen ps.length (lo + 2)) =
        (sigma 1 (p ^ n.factorization p) * (lo - 1)) * (sigProd n ps * oddDen ps.length (lo + 2)) := by ring
      _ ≤ (p ^ n.factorization p * lo) * (numProd n ps * oddNum ps.length (lo + 2)) :=
        Nat.mul_le_mul hs hR
      _ = p ^ n.factorization p * numProd n ps * (lo * oddNum ps.length (lo + 2)) := by ring

lemma oddDen_pos (k : ℕ) {lo : ℕ} (hlo : 2 ≤ lo) : 0 < oddDen k lo := by
  induction k generalizing lo with
  | zero => simp [oddDen]
  | succ k ih =>
    exact Nat.mul_pos (by omega) (ih (by omega : 2 ≤ lo + 2))

lemma dead_sound {n m lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hlo0 : 2 ≤ lo) (hlo : ∀ p ∈ ps, lo ≤ p)
    (htest : dead ps.length lo m (sigma 1 m) = true) : False := by
  obtain ⟨hn, hr⟩ := h.tailBounds (by omega) hlo
  simp only [dead, Bool.or_eq_true, decide_eq_true_eq] at htest
  rcases htest with hsz | hratio
  · have hl := hsz.trans (Nat.mul_le_mul_left m hn)
    exact (not_le_of_gt P.size) (h.eq_mul ▸ hl)
  · have hab := P.abund
    rw [h.sigma_eq] at hab
    nth_rw 1 [h.eq_mul] at hab
    have hx := Nat.mul_lt_mul_of_pos_right hab (oddDen_pos ps.length hlo0)
    have hy := Nat.mul_le_mul_left (sigma 1 m) hr
    have hz := Nat.mul_le_mul_right (numProd n ps) hratio
    linarith only [hx, hy, hz]

lemma Rest.cut_le {n m p : ℕ} {ps : List ℕ} (P : Problem n)
    (h : Rest n m (p :: ps)) (hne : ps ≠ []) :
    sigma 1 m / (2 * m - sigma 1 m) + 1 ≤ p := by
  have hdef := h.deficient P (by simp)
  have hd : m * p ∣ m * p ^ n.factorization p := by
    simpa using mul_dvd_mul_left m (pow_dvd_pow p (h.exp p (by simp)))
  have hdef' := sigma_deficient P.primitive (hd.trans h.push.m_dvd)
    ((Nat.le_of_dvd (h.push.m_pos P) hd).trans_lt (h.push.m_lt P hne))
  have hsig : sigma 1 (m * p) = sigma 1 m * (p + 1) := by
    simpa [powSum] using h.sigma_mul_head 1
  rw [hsig] at hdef'
  have h := congrArg (p * ·) (Nat.sub_add_cancel hdef.le)
  have hlt : sigma 1 m < p * (2 * m - sigma 1 m) := by linarith only [h, hdef']
  exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hlt

lemma trial_of_prime {p : ℕ} (hp : p.Prime) (fuel d : ℕ) (hd : 2 ≤ d) :
    trial p fuel d = true := by
  induction fuel generalizing d with
  | zero => rfl
  | succ k ih =>
    rw [trial]
    split
    · rfl
    · rename_i h
      rw [if_neg]
      · exact ih (d + 2) (by omega)
      · intro hmod
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | h1
        · omega
        · subst d
          have := hp.two_le
          nlinarith

private def sieveFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347]

lemma sieveProduct_eq : sieveProduct = sieveFactors.prod := by decide +kernel

lemma sieveFactors_small : ∀ x ∈ sieveFactors, 0 < x ∧ x < 349 := by
  have h : sieveFactors.all (fun x => decide (0 < x ∧ x < 349)) = true := by decide +kernel
  simpa only [List.all_eq_true, decide_eq_true_eq] using h

lemma prime_not_dvd_prod_of_lt {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (hsmall : ∀ x ∈ ps, 0 < x ∧ x < p) : ¬ p ∣ ps.prod := by
  induction ps with
  | nil => simpa using hp.not_dvd_one
  | cons q qs ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with hd | hd
    · exact (not_le_of_gt (hsmall q (by simp)).2) (Nat.le_of_dvd (hsmall q (by simp)).1 hd)
    · exact ih (fun x hx => hsmall x (by simp [hx])) hd

lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  unfold isPrimeB
  split
  · exact trial_of_prime hp _ _ (by decide)
  · rename_i hlo
    have hnd : ¬ p ∣ sieveProduct := by
      rw [sieveProduct_eq]
      exact prime_not_dvd_prod_of_lt hp _ (fun x hx =>
        ⟨(sieveFactors_small x hx).1, (sieveFactors_small x hx).2.trans_le (by omega)⟩)
    rw [if_neg (not_not.mpr (hp.coprime_iff_not_dvd.mpr hnd))]
    split
    · rfl
    · exact trial_of_prime hp _ _ (by decide)

lemma oddAtLeast_ge (x : ℕ) : x ≤ oddAtLeast x := by
  unfold oddAtLeast
  split <;> omega

lemma oddAtLeast_le {x p : ℕ} (hle : x ≤ p) (hp : Odd p) : oddAtLeast x ≤ p := by
  obtain ⟨a, ha⟩ := hp
  unfold oddAtLeast
  split <;> omega

lemma oddAtLeast_odd (x : ℕ) : Odd (oddAtLeast x) := by
  refine ⟨x / 2, ?_⟩
  unfold oddAtLeast
  split <;> omega

lemma Rest.head_mul_le {n m p : ℕ} {ps : List ℕ}
    (P : Problem n) (h : Rest n m (p :: ps)) : m * p ≤ n := by
  have hd : m * p ∣ m * p ^ n.factorization p := by
    simpa using mul_dvd_mul_left m (pow_dvd_pow p (h.exp p (by simp)))
  exact Nat.le_of_dvd P.abundant.pos (hd.trans h.push.m_dvd)

lemma Rest.head_upper {n m p : ℕ} {ps : List ℕ}
    (P : Problem n) (h : Rest n m (p :: ps)) :
    p ≤ scanCap (p :: ps).length m (sigma 1 m) := by
  unfold scanCap
  dsimp only
  split
  · rename_i ht
    by_contra! hh
    apply dead_sound P h (Nat.le_add_left 2 _) _ ht
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hh.le
    · exact hh.le.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le
  · apply (Nat.le_div_iff_mul_le (h.m_pos P)).mpr
    rw [mul_comm]
    exact (h.head_mul_le P).trans (Nat.le_sub_one_of_lt P.size)

lemma Rest.dense_of_large {n m : ℕ} {ps : List ℕ} (h : Rest n m ps)
    (P : Problem n) (hm : Dense m) (hbig : 400000000000 ≤ m) : Dense n := by
  induction ps generalizing m with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    exact he ▸ hm
  | cons p ps ih =>
    have hp := h.prime p (by simp)
    have hle := h.head_mul_le P
    have hh := (Nat.mul_le_mul_right p hbig).trans hle
    have hstep : (p + 1) * 198 ≤ 2 * m := by
      have hs : n < 1000000000000000000000 := P.size
      omega
    exact ih h.push (hm.liftPow hp (h.free _ (by simp)) hstep)
      (hbig.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)))

private def ExcessAdmissible (holes : List ℕ) (n : ℕ) : Prop :=
  66 ≤ sigma 1 n - 2 * n ∨ sigma 1 n - 2 * n ∉ holes

lemma skipExcess_sound {holes : List ℕ} {n m : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (ht : skipExcess holes m (sigma 1 m) = true) : ExcessAdmissible holes n := by
  let T := sigma 1 m
  let E := sigma 1 n - 2 * n
  let Q := numProd n ps
  have he : 0 < E := by have := P.abund; omega
  have hEQ : E + (2 * m) * Q = T * sigProd n ps := by
    have hsum := Nat.sub_add_cancel P.abund.le
    change E + 2 * n = sigma 1 n at hsum
    rw [h.sigma_eq] at hsum
    convert hsum using 1
    rw [h.eq_mul, mul_assoc]
  change skipExcess holes m T = true at ht
  unfold skipExcess at ht
  dsimp only at ht
  split at ht
  · rename_i hg
    set g := (2 * m).gcd T with hg'
    have h1 : g ∣ (2 * m) * Q := (Nat.gcd_dvd_left _ _).trans (dvd_mul_right _ _)
    have h2 : g ∣ T * sigProd n ps := (Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)
    have hE : g ∣ E := by
      have hh := Nat.dvd_sub h2 h1
      rwa [← hEQ, Nat.add_sub_cancel] at hh
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hg
    rcases hg with hh | hh
    · exact Or.inl (hh.trans (Nat.le_of_dvd he hE))
    · right
      intro hmem
      have hneq := List.all_eq_true.mp hh E hmem
      simp [Nat.mod_eq_zero_of_dvd hE] at hneq
  · left
    split at ht
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      let v := modCoeff ((LIMIT - 1) / m) T 40 T (2 * m - T) 0 1
      change 0 < v ∧ (v * (2 * m) % T) * ((LIMIT - 1) / m) + 65 * v < T at ht
      have hQ : Q ≤ (LIMIT - 1) / m := by
        apply (Nat.le_div_iff_mul_le (h.m_pos P)).mpr
        rw [Nat.mul_comm, ← h.eq_mul]
        exact Nat.le_sub_one_of_lt P.size
      by_contra! hE
      have hh : v * E + (v * (2 * m) % T) * Q < T := calc
        _ ≤ 65 * v + (v * (2 * m) % T) * ((LIMIT - 1) / m) := by
          rw [mul_comm 65 v]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega))
            (Nat.mul_le_mul_left _ hQ)
        _ < T := by simpa [add_comm] using ht.2
      let A := v * (2 * m)
      have hmod : (v * E + A % T * Q) % T = 0 := by
        have hsum : v * E + A * Q = T * (v * sigProd n ps) := by
          have h := congrArg (v * ·) hEQ
          simp only [Nat.mul_add, A] at h ⊢
          linarith only [h]
        have h0 : (v * E + A * Q) % T = 0 := by rw [hsum, Nat.mul_mod_right]
        have hcong : A % T ≡ A [MOD T] := by simp [Nat.ModEq]
        have h0' : v * E + A * Q ≡ 0 [MOD T] := by simpa [Nat.ModEq] using h0
        simpa [Nat.ModEq] using ((Nat.ModEq.refl (v * E)).add (hcong.mul_right Q)).trans h0'
      have hpos := Nat.mul_pos ht.1 he
      change (v * E + (v * (2 * m) % T) * Q) % T = 0 at hmod
      rw [Nat.mod_eq_of_lt hh] at hmod
      omega
    · simp at ht

lemma Rest.all_ge_head {n m p b : ℕ} {ps : List ℕ}
    (h : Rest n m (p :: ps)) (hb : b ≤ p) : ∀ q ∈ p :: ps, b ≤ q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hb
  · exact hb.trans ((List.pairwise_cons.mp h.sorted).1 q hq).le

lemma Rest.floor_push {n m m₀ p lo : ℕ} {ps : List ℕ} (h : Rest n m (p :: ps))
    (hm : m₀ ≤ m) (hlo : lo ≤ p) : m₀ * lo ≤ m * p ^ n.factorization p := by
  have hpow := Nat.le_self_pow (show n.factorization p ≠ 0 by
    have := h.exp p (by simp); omega) p
  exact Nat.mul_le_mul hm (hlo.trans hpow)

lemma cap_lift {b m p : ℕ} (hb : b = 2 * m / 198) (hp : p < b) :
    (p + 1) * 198 ≤ 2 * m := by
  have hdiv := Nat.mul_div_le (2 * m) 198
  omega

lemma sizeCovered_sound {n m m₀ lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m ps)
    (hm : Dense m) (hm₀ : m₀ ≤ m) (hlo : ∀ p ∈ ps, lo ≤ p)
    (hc : sizeCovered ps.length lo m₀ = true) : Dense n := by
  induction ps generalizing m m₀ lo with
  | nil =>
    have he : n = m := by simpa [numProd] using h.eq_mul
    rwa [he]
  | cons p ps ih =>
    simp only [List.length_cons, sizeCovered, Bool.and_eq_true, decide_eq_true_eq] at hc
    set b := 2 * m₀ / 198 with hb
    have hplo := hlo p (by simp)
    have hpb : p < b := by
      by_contra! hle
      have hb0 : 1 ≤ b := by have := hc.1.1; omega
      obtain ⟨hN, _⟩ := h.tailBounds hb0 (h.all_ge_head hle)
      exact (not_le_of_gt P.size) (hc.1.2.trans
        (h.eq_mul ▸ Nat.mul_le_mul hm₀ hN))
    have hstep := (cap_lift hb hpb).trans (Nat.mul_le_mul_left 2 hm₀)
    exact ih h.push (hm.liftPow (h.prime p (by simp)) (h.free p (by simp)) hstep)
      (h.floor_push hm₀ hplo) (h.lower_next hplo) hc.2

lemma coverAhead_sound {n m p lo : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m (p :: ps))
    (hm : Dense m) (hlo : lo ≤ p) (hc : coverAhead (p :: ps).length lo m (sigma 1 m) = true) :
    Dense n := by
  simp only [coverAhead, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
    Nat.add_sub_cancel] at hc
  let b := 2 * m / 198
  have hpb : p < b := by
    by_contra! hle
    exact dead_sound P h hc.1.1 (h.all_ge_head hle) hc.1.2
  have hstep := cap_lift (rfl : b = 2 * m / 198) hpb
  exact sizeCovered_sound P h.push (hm.liftPow (h.prime p (by simp)) (h.free p (by simp)) hstep)
    (h.floor_push le_rfl hlo) (h.lower_next hlo) hc.2

lemma scanPow_sound {n m p : ℕ} {ps : List ℕ} (P : Problem n) (h : Rest n m (p :: ps))
    (hne : ps ≠ []) {reserve : ℕ} (hres : reserve ≤ numProd n ps)
    {test : ℕ → ℕ → Bool} {fuel e : ℕ} (he : e ≤ n.factorization p)
    (hc : scanPow test p m (sigma 1 m) reserve fuel (p ^ e) (powSum p e) = true) :
    test (m * p ^ n.factorization p) (sigma 1 (m * p ^ n.factorization p)) = true := by
  induction fuel generalizing e with
  | zero => simp [scanPow] at hc
  | succ fuel ih =>
    have hp := h.prime p (by simp)
    have hdiv := mul_dvd_mul_left m (pow_dvd_pow p he)
    have hlt := (Nat.le_of_dvd (h.push.m_pos P) hdiv).trans_lt (h.push.m_lt P hne)
    have hdef := sigma_deficient P.primitive (hdiv.trans h.push.m_dvd) hlt
    rw [h.sigma_mul_head e] at hdef
    have hpm := Nat.pow_le_pow_right hp.pos he
    have hsize : m * p ^ e * reserve < LIMIT :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left m hpm) hres).trans_lt
        (h.push.eq_mul ▸ P.size)
    simp only [scanPow, not_le.mpr hsize, not_le.mpr hdef, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true] at hc
    by_cases hh : e = n.factorization p
    · rw [← hh, h.sigma_mul_head e]
      exact hc.1
    · apply ih (e := e + 1) (by omega)
      simpa only [pow_succ, powSum] using hc.2

lemma walkOdd_sound {prune test : ℕ → Bool} {lo i cnt : ℕ} (hi : i < cnt)
    (hp : ∀ q, lo ≤ q → q ≤ lo + 2 * i → prune q = true → False)
    (hc : walkOdd prune test cnt lo = true) : test (lo + 2 * i) = true := by
  induction cnt generalizing lo i with
  | zero => omega
  | succ cnt ih =>
    rw [walkOdd] at hc
    by_cases hh : test lo = true
    · rw [if_pos hh] at hc
      cases i with
      | zero => simpa using hh
      | succ i =>
        rw [show lo + 2 * (i + 1) = lo + 2 + 2 * i by omega] at hp ⊢
        exact ih (by omega) (fun z hz => hp z (by omega)) hc
    · rw [if_neg hh] at hc
      exact (hp lo le_rfl (by omega) hc).elim

lemma scanOdd_sound {prune test : ℕ → Bool} {fuel lo i cnt : ℕ} (hi : i < cnt)
    (hp : ∀ q, lo ≤ q → q ≤ lo + 2 * i → prune q = true → False)
    (hc : scanOdd prune test fuel lo cnt = true) : test (lo + 2 * i) = true := by
  induction fuel generalizing lo i cnt with
  | zero => simp [scanOdd] at hc
  | succ fuel ih =>
    rw [scanOdd, if_neg (fun h => hp lo le_rfl (by omega) h)] at hc
    split at hc
    · exact walkOdd_sound hi hp hc
    · simp only [Bool.and_eq_true] at hc
      have hsplit := hc
      by_cases hleft : i < cnt / 2
      · exact ih hleft hp hsplit.1
      · have heq : lo + 2 * i = (lo + 2 * (cnt / 2)) + 2 * (i - cnt / 2) := by omega
        rw [heq] at hp ⊢
        exact ih (by omega) (fun z hz => hp z (by omega)) hsplit.2

lemma Rest.tailData_one {n m p : ℕ} (P : Problem n) (h : Rest n m [p]) :
    TailData n m p (n.factorization p) :=
  ⟨h.prime p (by simp), h.exp p (by simp), h.free p (by simp), by simpa [numProd] using h.eq_mul,
    P.abundant, P.primitive⟩

lemma checkLast_sound {holes : List ℕ} {n m p lo : ℕ} {done : Bool} (P : Problem n)
    (h : Rest n m [p]) (hlo : lo ≤ p) (hm : Dense m)
    (hdone : done = true → ExcessAdmissible holes n)
    (hc : checkLast done lo m (sigma 1 m) = true) :
    Dense n ∧ ExcessAdmissible holes n := by
  let a := n.factorization p
  have ht : TailData n m p a := h.tailData_one P
  let T := sigma 1 m
  let g := 2 * m - T
  have hdef : T < 2 * m := h.deficient P (by simp)
  have hg : 0 < g := by omega
  have hge : g + T = 2 * m := by omega
  have htail : p * g < 2 * m := ht.tail_gap_lt
  have hmul := h.head_mul_le P
  set hi := min ((2 * m - 1) / g) ((LIMIT - 1) / m) with hhi
  have hpHi : p ≤ hi := by
    apply le_min
    · exact (Nat.le_div_iff_mul_le hg).mpr (by omega)
    · exact (Nat.le_div_iff_mul_le (h.m_pos P)).mpr (by
        rw [mul_comm]; exact hmul.trans (Nat.le_sub_one_of_lt P.size))
  change (if hi < lo then true else _) = true at hc
  rw [if_neg (not_lt.mpr (hlo.trans hpHi))] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hstep := (Nat.mul_le_mul_right 198 (Nat.add_le_add_right hpHi 1)).trans hc.1
  have hd : Dense n := ht.eq_mul ▸ hm.liftPow ht.prime ht.free (by simpa using hstep)
  refine ⟨hd, ?_⟩
  cases done with
  | true => exact hdone rfl
  | false =>
    left
    have hh := hc.2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hh
    have hgap : 66 ≤ g := hh.1.1
    by_cases ha : a = 1
    · have hn : n = m * p := by rw [ht.eq_mul, ha, pow_one]
      have hs : sigma 1 n = T * (p + 1) := by
        have := ht.sigma_eq
        rwa [ha, powSum, powSum, one_mul] at this
      have hab := P.abund
      rw [hs, hn] at hab
      have heq := congrArg (p * ·) hge
      have hsg : p * g < T := by linarith only [hab, heq]
      have he : sigma 1 n - 2 * n = T - p * g := by
        have hident : T * (p + 1) = 2 * (m * p) + (T - p * g) := by
          linarith only [heq, Nat.sub_add_cancel hsg.le]
        rw [hs, hn, hident, Nat.add_sub_cancel_left]
      by_contra! hlt
      rw [he] at hlt
      have hpEq : (T - 1) / g = p := by
        apply le_antisymm
        · apply Nat.lt_succ_iff.mp
          apply (Nat.div_lt_iff_lt_mul hg).mpr
          change T - 1 < (p + 1) * g
          rw [add_mul, one_mul]
          omega
        · exact (Nat.le_div_iff_mul_le hg).mpr (by omega)
      have hsz : m * p < LIMIT := hmul.trans_lt P.size
      have hlin := hh.1.2
      change (if ((T - 1) / g < lo || LIMIT ≤ m * ((T - 1) / g) ||
          66 ≤ T - ((T - 1) / g) * g) then true else !isPrimeB ((T - 1) / g)) = true at hlin
      rw [hpEq] at hlin
      simp [not_lt.mpr hlo, not_le.mpr hsz, not_le.mpr hlt, isPrimeB_of_prime ht.prime] at hlin
    · have h2 : 2 ≤ a := by have := ht.exp; omega
      have hp2 : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right ht.prime.pos h2
      have hp_lt : p < p ^ a := by
        calc p = p * 1 := by simp
          _ < p * p := Nat.mul_lt_mul_of_pos_left ht.prime.one_lt ht.prime.pos
          _ = p ^ 2 := (pow_two p).symm
          _ ≤ p ^ a := hp2
      have hdvd : m * p ∣ n := by
        rw [ht.eq_mul]; simpa using mul_dvd_mul_left m (pow_dvd_pow p ht.exp)
      have hdef' := sigma_deficient P.primitive hdvd (by
        rw [ht.eq_mul]; exact Nat.mul_lt_mul_of_pos_left hp_lt (h.m_pos P))
      have hs : sigma 1 (m * p) = T * (p + 1) := by
        simpa [powSum] using h.sigma_mul_head 1
      rw [hs] at hdef'
      have heq := congrArg (p * ·) hge
      have hsg : T < p * g := by linarith only [hdef', heq]
      have hpEq : T / g + 1 = p := by
        apply le_antisymm ((Nat.div_lt_iff_lt_mul hg).mpr hsg)
        have hh : (p - 1) * g ≤ T := by
          have hh : (p - 1) * g + g = p * g := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel ht.prime.pos]
          omega
        have hh := (Nat.le_div_iff_mul_le hg).mpr hh
        omega
      have hsz : m * p * p < LIMIT := by
        have hle : m * p ^ 2 ≤ n := ht.eq_mul ▸ Nat.mul_le_mul_left _ hp2
        simpa [pow_two, mul_assoc] using hle.trans_lt P.size
      have hpow := hh.2
      change (if (T / g + 1 < lo || 2 * m ≤ (T / g + 1) * g ||
          LIMIT ≤ m * (T / g + 1) * (T / g + 1)) then true
        else if !isPrimeB (T / g + 1) then true else checkPowers m T (T / g + 1) 20 2) = true at hpow
      rw [hpEq] at hpow
      simp [not_lt.mpr hlo, not_le.mpr htail, not_le.mpr hsz, isPrimeB_of_prime ht.prime] at hpow
      exact checkPowers_sound ht P.size h2 hpow

set_option maxHeartbeats 1000000 in
lemma checkTail_sound {holes : List ℕ} {n : ℕ} (P : Problem n) :
    ∀ {ps m lo done}, Rest n m ps → 2 ≤ lo → (∀ p ∈ ps, lo ≤ p) → Dense m →
      (done = true → ExcessAdmissible holes n) →
      checkTail holes ps.length done lo m (sigma 1 m) = true →
      Dense n ∧ ExcessAdmissible holes n
  | [], m, _, done, h, _, _, hm, hd, hc => by
    have he : n = m := by simpa [numProd] using h.eq_mul
    exact ⟨he ▸ hm, hd hc⟩
  | [p], m, lo, done, h, hlo0, hlo, hm, hd, hc => by
    have hdef := h.deficient P (by simp)
    have hdead : ¬ dead 1 lo m (sigma 1 m) = true :=
      fun hh => dead_sound P h hlo0 hlo hh
    rw [List.length_cons, List.length_nil, checkTail] at hc
    have hb : ¬ (decide (2 * m ≤ sigma 1 m) || dead 1 lo m (sigma 1 m)) = true := by
      simp [not_le.mpr hdef, hdead]
    rw [if_neg hb] at hc
    by_cases hw : done = true ∧ 400000000000 ≤ m
    · exact ⟨h.dense_of_large P hm hw.2, hd hw.1⟩
    · rw [if_neg (by simpa only [Bool.and_eq_true, decide_eq_true_eq] using hw)] at hc
      exact checkLast_sound P h (hlo p (by simp)) hm hd hc
  | p :: q :: ps, m, lo, done, h, hlo0, hlo, hm, hd, hc => by
    let k := (p :: q :: ps).length
    let T := sigma 1 m
    let first := oddAtLeast (max lo (T / (2 * m - T) + 1))
    have hl₁ : lo ≤ first := (le_max_left _ _).trans (oddAtLeast_ge _)
    have hl₂ : first ≤ p := oddAtLeast_le
      (max_le (hlo p (by simp)) (h.cut_le P (by simp))) (h.odd p (by simp))
    have hdef := h.deficient P (by simp)
    have hdead : ¬ dead k first m T = true :=
      fun hh => dead_sound P h (hlo0.trans hl₁) (h.all_ge_head hl₂) hh
    let enough := done || skipExcess holes m T
    have hEnough : enough = true → ExcessAdmissible holes n := by
      intro he
      simp only [enough, Bool.or_eq_true] at he
      rcases he with h1 | h2
      · exact hd h1
      · exact skipExcess_sound P h h2
    rw [List.length_cons, List.length_cons, checkTail, if_neg (not_le.mpr hdef)] at hc
    change (if dead k first m T then true else _) = true at hc
    rw [if_neg hdead] at hc
    change (if enough && (decide (400000000000 ≤ m) || coverAhead k first m T)
      then true else _) = true at hc
    split at hc
    · rename_i htest
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htest
      obtain ⟨he, hw | hw⟩ := htest
      · exact ⟨h.dense_of_large P hm hw, hEnough he⟩
      · exact ⟨coverAhead_sound P h hm hl₂ hw, hEnough he⟩
    · let test := fun z =>
        if !isPrimeB z then true else
          decide ((z + 1) * 198 ≤ 2 * m) &&
            scanPow (checkTail holes (q :: ps).length enough (z + 2)) z m T
              (oddNum (q :: ps).length (z + 2)) 20 z (z + 1)
      change scanOdd (fun z => dead k z m T) test 64 first
        ((scanCap k m T - first) / 2 + 1) = true at hc
      have hpI : ∃ i, p = first + 2 * i := by
        obtain ⟨a, ha⟩ := h.odd p (by simp)
        obtain ⟨b, hb⟩ := oddAtLeast_odd (max lo (T / (2 * m - T) + 1))
        exact ⟨a - b, by change first = 2 * b + 1 at hb; omega⟩
      obtain ⟨i, hi⟩ := hpI
      have hupper := h.head_upper P
      have hi' : i < (scanCap k m T - first) / 2 + 1 := by
        change p ≤ scanCap k m T at hupper
        omega
      have hpDead (z : ℕ) (hz₀ : first ≤ z) (hz : z ≤ first + 2 * i)
          (ht : dead k z m T = true) : False :=
        dead_sound P h ((hlo0.trans hl₁).trans hz₀) (h.all_ge_head (hi ▸ hz)) ht
      have ht := scanOdd_sound hi' hpDead hc
      rw [← hi] at ht
      have hp := h.prime p (by simp)
      simp only [test, isPrimeB_of_prime hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      have hnext := h.lower_next (lo := p) le_rfl
      have hres := (h.push.tailBounds (by omega : 1 ≤ p + 2) hnext).1
      have hpw := scanPow_sound P h (by simp) hres (e := 1) (h.exp p (by simp))
        (by simpa [powSum] using ht.2)
      exact checkTail_sound P h.push (by omega) hnext
        (hm.liftPow hp (h.free p (by simp)) ht.1) hEnough hpw


private def holesAt : ℕ → ℕ → List ℕ
  | 17, 19 => [2, 5, 6, 7, 8, 9, 10, 26, 38]
  | 17, 23 => [2, 5, 6, 7, 8, 9, 10, 19, 22]
  | 19, 23 => [2, 5, 6, 7, 8, 9, 10, 18, 21, 29, 41]
  | _, _ => []

-- Scan the exponents of the remaining fixed primes before starting the
-- ordered suffix search. The first two prime powers are already assigned.
private def scanFixed (s t : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], m, T => checkTail (holesAt s t) 5 false (t + 2) m T
  | p :: ps, m, T =>
    scanPow (scanFixed s t ps) p m T (ps.prod * oddNum 5 (t + 2)) 20 p (p + 1)

private def checkEleven (s t a : ℕ) : Bool :=
  scanFixed s t [13, s, t] (3 * 11 ^ a) (4 * powSum 11 a)

lemma initialRest {n s t : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (hs : n.primeFactors.sort = 3 :: 11 :: 13 :: s :: t :: ps) :
    Rest n (3 ^ n.factorization 3) (11 :: 13 :: s :: t :: ps) := by
  have hsort : (3 :: 11 :: 13 :: s :: t :: ps).Pairwise (· < ·) :=
    hs ▸ List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  have hpair := List.pairwise_cons.mp hsort
  have hmem (p : ℕ) (hp : p ∈ 11 :: 13 :: s :: t :: ps) : p ∈ n.primeFactors := by
    rw [← Finset.mem_sort (r := (· ≤ ·)), hs]
    exact List.mem_cons_of_mem _ hp
  refine ⟨hpair.2, fun p hp => Nat.prime_of_mem_primeFactors (hmem p hp),
    fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hmem p hp)), ?_, ?_, ?_⟩
  · intro p hp
    have hq := hmem p hp
    exact (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      P.abundant.pos.ne' (Nat.dvd_of_mem_primeFactors hq)
  · intro p hp hd
    have hpp := Nat.prime_of_mem_primeFactors (hmem p hp)
    have h' := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp (hpp.dvd_of_dvd_pow hd)
    exact (hpair.1 p hp).ne h'.symm
  · have he := Nat.prod_primeFactors_pow_factorization P.abundant.pos.ne'
    rw [← Finset.sort_toFinset n.primeFactors (· ≤ ·),
      List.prod_toFinset _ (Finset.sort_nodup n.primeFactors (· ≤ ·)), hs] at he
    exact he

lemma scanFixed_sound {n s t : ℕ} {ps : List ℕ} (P : Problem n)
    (hlen : ps.length = 5) (hlo : ∀ p ∈ ps, t + 2 ≤ p) :
    ∀ {cs : List ℕ} {m : ℕ}, Rest n m (cs ++ ps) →
      Dense (m * numProd n cs) → scanFixed s t cs m (sigma 1 m) = true →
      Dense n ∧ ExcessAdmissible (holesAt s t) n := by
  intro cs
  induction cs with
  | nil =>
    intro m h hm hc
    simp only [numProd, List.map_nil, List.prod_nil, mul_one] at hm
    simp only [List.nil_append] at h
    apply checkTail_sound P h (by omega) hlo hm (done := false) (by simp)
    simpa only [hlen, scanFixed] using hc
  | cons p cs ih =>
    intro m h hm hc
    change Rest n m (p :: (cs ++ ps)) at h
    have hne : cs ++ ps ≠ [] := by
      intro hz
      have hh := congrArg List.length hz
      simp [hlen] at hh
    have htail : Rest n (m * p ^ n.factorization p * numProd n cs) ps := by
      have hr : ∀ {ds : List ℕ} {v : ℕ}, Rest n v (ds ++ ps) →
          Rest n (v * numProd n ds) ps := by
        intro ds
        induction ds with
        | nil =>
          intro v hd
          simpa [numProd] using hd
        | cons q ds ih =>
          intro v hd
          change Rest n v (q :: (ds ++ ps)) at hd
          simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using ih hd.push
      exact hr h.push
    have h1 (q : ℕ) (hq : q ∈ cs) : q ≤ q ^ n.factorization q := by
      have hmem : q ∈ p :: (cs ++ ps) :=
        List.mem_cons_of_mem _ (List.mem_append_left _ hq)
      exact Nat.le_self_pow (by have := h.exp q hmem; omega) q
    have hcore : cs.prod ≤ numProd n cs := by
      clear h hm hc ih htail hne
      induction cs with
      | nil => simp [numProd]
      | cons q qs ihc =>
        simp only [numProd, List.prod_cons, List.map_cons]
        exact Nat.mul_le_mul (h1 q (by simp)) (ihc (fun r hr => h1 r (by simp [hr])))
    have hbound := (htail.tailBounds (by omega : 1 ≤ t + 2) hlo).1
    rw [hlen] at hbound
    have hres : cs.prod * oddNum 5 (t + 2) ≤ numProd n (cs ++ ps) := by
      simp only [numProd, List.map_append, List.prod_append]
      exact Nat.mul_le_mul hcore hbound
    have hcheck := scanPow_sound P h hne hres (e := 1) (h.exp p (by simp))
      (by simpa only [pow_one, powSum, one_mul, scanFixed] using hc)
    apply ih h.push _ hcheck
    simpa only [numProd, List.map_cons, List.prod_cons, mul_assoc] using hm

lemma firstDense {n s t : ℕ} {ps : List ℕ}
    (h : Rest n 3 (11 :: 13 :: s :: t :: ps)) (hs : s ≤ 23) (ht : t ≤ 23)
    (hc : checkBase s t 11 = true) :
    Dense ((((3 * 11 ^ n.factorization 11) * 13 ^ n.factorization 13) *
      s ^ n.factorization s) * t ^ n.factorization t) := by
  let f := n.factorization
  obtain ⟨A, hsmall, hcover, hbase⟩ := baseSeed hc
  have h11 := extend_pow (p := 11) (by decide) (by decide) hsmall hbase (f 11 - 1)
  have h13 := extend_pow (p := 13) (by decide) (by decide) hsmall h11 (f 13 - 1)
  have hs' := extend_pow (h.prime s (by simp)).pos hs hsmall h13 (f s - 1)
  have ht' := extend_pow (h.prime t (by simp)).pos ht hsmall hs' (f t - 1)
  have heq : baseNumber s t * 11 ^ (f 11 - 1) * 13 ^ (f 13 - 1) * s ^ (f s - 1) *
      t ^ (f t - 1) = 3 * 11 ^ f 11 * 13 ^ f 13 * s ^ f s * t ^ f t := by
    calc _ = 3 * (11 * 11 ^ (f 11 - 1)) * (13 * 13 ^ (f 13 - 1)) *
          (s * s ^ (f s - 1)) * (t * t ^ (f t - 1)) := by
            unfold baseNumber
            ac_rfl
      _ = _ := by
        rw [← pow_eq_one_mul (h.exp 11 (by simp)), ← pow_eq_one_mul (h.exp 13 (by simp)),
          ← pow_eq_one_mul (h.exp s (by simp)), ← pow_eq_one_mul (h.exp t (by simp))]
  exact heq ▸ ht'.dense hcover

private def checkHoles (s t : ℕ) : Bool :=
  let M := baseNumber s t
  let ds := (baseDivs s t).filter (· < 66)
  strictlyInc ds &&
    ds.all (fun x => M % x == 0 && decide (x < M)) &&
    (List.range' 1 65).all (fun x => decide (x ∈ holesAt s t) || (subsetMask ds).testBit x)

lemma smallPseudo {n s t : ℕ} (P : Problem n) (hc : checkHoles s t = true)
    (hd : baseNumber s t ∣ n)
    (he : sigma 1 n - 2 * n < 66) (hmem : sigma 1 n - 2 * n ∉ holesAt s t) : n.Pseudoperfect := by
  set M := baseNumber s t with hM
  set ds := (baseDivs s t).filter (· < 66) with hds
  let e := sigma 1 n - 2 * n
  have he₀ : 1 ≤ e := by have := P.abund; omega
  have her : e ∈ List.range' 1 65 := List.mem_range'_1.mpr ⟨he₀, he⟩
  simp only [checkHoles, ← hM, ← hds, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hc
  have hbits := (hc.2 e her).resolve_left hmem
  obtain ⟨A, hA, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hc.1.1) hbits
  refine pseudoperfect_of_excess_subset P.abundant (t := A) ?_ hsum
  intro x hx
  have hxx := hc.1.2 x (List.mem_toFinset.mp (hA hx))
  exact Nat.mem_properDivisors.mpr ⟨(Nat.dvd_of_mod_eq_zero hxx.1).trans hd,
    hxx.2.trans_le (Nat.le_of_dvd P.abundant.pos hd)⟩

lemma checkEleven_sound {n s t : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (h3 : n.factorization 3 = 1)
    (hsort : n.primeFactors.sort = [3, 11, 13, s, t] ++ ps)
    (hlen : ps.length = 5) (hs : s ≤ 23) (ht : t ≤ 23)
    (hb : checkBase s t 11 = true) (hsum : checkHoles s t = true)
    (hc : checkEleven s t (n.factorization 11) = true) : n.Pseudoperfect := by
  have h : Rest n 3 (11 :: 13 :: s :: t :: ps) := by
    have hh := initialRest (ps := ps) P ho hsort
    rw [h3, pow_one] at hh
    exact hh
  let f := n.factorization
  let m := 3 * 11 ^ f 11
  have hm : Rest n m (13 :: s :: t :: ps) := h.push
  have htRest := hm.push.push.push
  have hnext := hm.push.push.lower_next (lo := t) le_rfl
  have hden := firstDense h hs ht hb
  have hmSig : sigma 1 m = 4 * powSum 11 (f 11) := by
    change sigma 1 (3 * 11 ^ f 11) = _
    rw [h.sigma_mul_head]
    have hs3 : sigma 1 3 = 4 := by
      simpa [powSum] using (powSum_eq_sigma Nat.prime_three 1).symm
    rw [hs3]
  have hc' : scanFixed s t [13, s, t] m (sigma 1 m) = true := by
    rw [hmSig]
    exact hc
  obtain ⟨hD, hE⟩ := scanFixed_sound P hlen hnext (cs := [13, s, t]) hm
    (by simpa only [numProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, ← mul_assoc] using hden) hc'
  by_cases he : 66 ≤ sigma 1 n - 2 * n
  · exact hD.toPseudo P (by omega) he
  · have hd : baseNumber s t ∣ ((m * 13 ^ f 13) * s ^ f s) * t ^ f t := by
      unfold baseNumber m
      exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul dvd_rfl (by simpa only [pow_one] using pow_dvd_pow 11 (h.exp 11 (by simp))))
        (by simpa only [pow_one] using pow_dvd_pow 13 (h.exp 13 (by simp))))
        (by simpa only [pow_one] using pow_dvd_pow s (h.exp s (by simp))))
        (by simpa only [pow_one] using pow_dvd_pow t (h.exp t (by simp)))
    exact smallPseudo P hsum (hd.trans htRest.m_dvd) (not_le.mp he) (hE.resolve_left he)

end ElevenCertificate

namespace ElevenCertificate

lemma seed_17_19 : checkBase 17 19 11 = true := by decide +kernel
lemma holes_17_19 : checkHoles 17 19 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_19_1 : checkEleven 17 19 1 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_19_2 : checkEleven 17 19 2 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_19_3 : checkEleven 17 19 3 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_19_4 : checkEleven 17 19 4 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_19_5 : checkEleven 17 19 5 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_19_6 : checkEleven 17 19 6 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_19_7 : checkEleven 17 19 7 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_19_8 : checkEleven 17 19 8 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_19_9 : checkEleven 17 19 9 = true := by decide +kernel

lemma check_17_19 {a : ℕ} (ha : 1 ≤ a) (hhi : a ≤ 9) :
    checkEleven 17 19 a = true := by
  have h : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_17_19_1
  · exact check_17_19_2
  · exact check_17_19_3
  · exact check_17_19_4
  · exact check_17_19_5
  · exact check_17_19_6
  · exact check_17_19_7
  · exact check_17_19_8
  · exact check_17_19_9

lemma seed_17_23 : checkBase 17 23 11 = true := by decide +kernel
lemma holes_17_23 : checkHoles 17 23 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_23_1 : checkEleven 17 23 1 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_23_2 : checkEleven 17 23 2 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_23_3 : checkEleven 17 23 3 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_23_4 : checkEleven 17 23 4 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_23_5 : checkEleven 17 23 5 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_23_6 : checkEleven 17 23 6 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_23_7 : checkEleven 17 23 7 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_23_8 : checkEleven 17 23 8 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_17_23_9 : checkEleven 17 23 9 = true := by decide +kernel

lemma check_17_23 {a : ℕ} (ha : 1 ≤ a) (hhi : a ≤ 9) :
    checkEleven 17 23 a = true := by
  have h : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_17_23_1
  · exact check_17_23_2
  · exact check_17_23_3
  · exact check_17_23_4
  · exact check_17_23_5
  · exact check_17_23_6
  · exact check_17_23_7
  · exact check_17_23_8
  · exact check_17_23_9

lemma seed_19_23 : checkBase 19 23 11 = true := by decide +kernel
lemma holes_19_23 : checkHoles 19 23 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_19_23_1 : checkEleven 19 23 1 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_19_23_2 : checkEleven 19 23 2 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_19_23_3 : checkEleven 19 23 3 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_19_23_4 : checkEleven 19 23 4 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_19_23_5 : checkEleven 19 23 5 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_19_23_6 : checkEleven 19 23 6 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_19_23_7 : checkEleven 19 23 7 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_19_23_8 : checkEleven 19 23 8 = true := by decide +kernel

set_option maxRecDepth 1024 in
set_option maxHeartbeats 25000000 in
lemma check_19_23_9 : checkEleven 19 23 9 = true := by decide +kernel

lemma check_19_23 {a : ℕ} (ha : 1 ≤ a) (hhi : a ≤ 9) :
    checkEleven 19 23 a = true := by
  have h : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_19_23_1
  · exact check_19_23_2
  · exact check_19_23_3
  · exact check_19_23_4
  · exact check_19_23_5
  · exact check_19_23_6
  · exact check_19_23_7
  · exact check_19_23_8
  · exact check_19_23_9

theorem close {n s t : ℕ} {ps : List ℕ} (P : Problem n) (ho : Odd n)
    (h3 : n.factorization 3 = 1)
    (hsort : n.primeFactors.sort = [3, 11, 13, s, t] ++ ps)
    (hlen : ps.length = 5)
    (hcases : (s = 17 ∧ (t = 19 ∨ t = 23)) ∨ (s = 19 ∧ t = 23))
    (hhi : n.factorization 11 ≤ 9) : n.Pseudoperfect := by
  have ha : 1 ≤ n.factorization 11 := (initialRest P ho hsort).exp 11 (by simp)
  rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact checkEleven_sound P ho h3 hsort hlen (by decide) (by decide)
      seed_17_19 holes_17_19 (check_17_19 ha hhi)
  · exact checkEleven_sound P ho h3 hsort hlen (by decide) (by decide)
      seed_17_23 holes_17_23 (check_17_23 ha hhi)
  · exact checkEleven_sound P ho h3 hsort hlen (by decide) (by decide)
      seed_19_23 holes_19_23 (check_19_23 ha hhi)

end ElevenCertificate

/- The inputs below are the ordered prime supports. The last exponent bound
is on the second prime, not the third. -/

def H1 : Prop :=
  ∀ (n r s : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.factorization 3 = 1 →
    n.primeFactors.sort = [3, 5, r, s] ++ ps → ps.length = 6 →
    r ∈ [7, 11, 13, 17, 19, 23, 29] → 13 ≤ s →
    s ≤ (if n.factorization 5 == 1 then
        match r with
        | 7 => 83
        | 11 => 41
        | 13 => 37
        | 17 => 31
        | 19 => 29
        | 23 => 29
        | _ => 29
      else
        match r with
        | 7 => 229
        | 11 => 67
        | 13 => 53
        | 17 => 43
        | 19 => 41
        | _ => 37) → n.factorization 5 ≤ 15 →
    (r = 29 → 2 ≤ n.factorization 5) → n.Pseudoperfect

def H2 : Prop :=
  ∀ (n r s : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) → n.factorization 3 = 1 →
    n.primeFactors.sort = [3, 7, r, s] ++ ps → ps.length = 6 →
    r ∈ [11, 13, 17, 19] →
    s ≤ (if n.factorization 7 == 1 then
        match r with
        | 11 => 29
        | 13 => 23
        | _ => 19
      else
        match r with
        | 11 => 31
        | 13 => 29
        | _ => 23) → n.factorization 7 ≤ 11 →
    (r = 19 → 2 ≤ n.factorization 7) → n.Pseudoperfect

theorem main : H1 → H2 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1.H1 := by
  intro h5 h7 n hn ho ha hprim h3dvd hcard hv3
  obtain ⟨q, r, s, t, ps, hs⟩ := withHeadThree ho ha.pos.ne' h3dvd hcard
  have hqprime := Nat.prime_of_mem_primeFactors (sortMem hs (p := q) (by simp))
  have hrprime := Nat.prime_of_mem_primeFactors (sortMem hs (p := r) (by simp))
  have hsprime := Nat.prime_of_mem_primeFactors (sortMem hs (p := s) (by simp))
  have htprime := Nat.prime_of_mem_primeFactors (sortMem hs (p := t) (by simp))
  have hqr := List.pairwise_iff_getElem.mp (sortPairwise hs) 1 2 (by simp) (by simp) (by decide)
  have hrs := List.pairwise_iff_getElem.mp (sortPairwise hs) 2 3 (by simp) (by simp) (by decide)
  have hst := List.pairwise_iff_getElem.mp (sortPairwise hs) 3 4 (by simp) (by simp) (by decide)
  change q < r at hqr
  change r < s at hrs
  change s < t at hst
  have hlo := List.pairwise_iff_getElem.mp (sortPairwise hs) 0 1 (by simp) (by simp) (by decide)
  change 3 < q at hlo
  have hqhi := head_le ha hcard (pre := [3]) hs (prefix3 hv3)
    (by decide +kernel : TailTest 9 12 (4/3))
  have hcases : q = 5 ∨ q = 7 ∨ q = 11 := by
    interval_cases q <;> first | decide | norm_num at hqprime
  rcases hcases with rfl | rfl | rfl
  · have hrlt := five_third_lt31 ha hn hcard hv3 hs
    have hrmem : r ∈ [7, 11, 13, 17, 19, 23, 29] := by
      interval_cases r <;> first | decide | norm_num at hrprime
    have hslo : 13 ≤ s := by
      by_contra! hslt
      have hsle : s ≤ 11 := by
        by_contra! hh
        have he : s = 12 := by omega
        subst s
        norm_num at hsprime
      have hr7 : r = 7 := by
        have hrle : r < 11 := by omega
        interval_cases r <;> first | decide | norm_num at hrprime
      subst r
      have hs11 : s = 11 := by interval_cases s <;> first | decide | norm_num at hsprime
      subst s
      exact no1155 ha hn hprim hcard hs
    have hshi := head_le ha hcard (pre := [3, 5, r]) hs
      (prefix3qr hv3 (secondIndex_bound (n := n) (q := 5) (by decide)) hrprime.two_le)
      (fourthFiveTest hrmem (n.factorization 5 == 1))
    have hval := exponentCap ha hn hcard hs hv3 (by decide +kernel : SizeTest 5 15)
    have hsix : (t :: ps).length = 6 :=
      tailLength hcard (pre := [3, 5, r, s]) hs
    have hrsq (he : r = 29) : 2 ≤ n.factorization 5 := by
      subst r
      have hepos : 0 < n.factorization 5 := valuation_pos ha.pos.ne' hs (by simp)
      by_contra! hlt
      have heq : n.factorization 5 = 1 := by omega
      rw [heq] at hshi
      change s ≤ 29 at hshi
      omega
    exact h5 n r s (t :: ps) hn ho ha hprim hv3 hs hsix hrmem hslo hshi hval hrsq
  · have hrle := head_le ha hcard (pre := [3, 7]) hs
      (prefix3q hv3 (powerIndex_le_ceiling (by decide : 2 ≤ 7) (n.factorization 7)))
      (by decide +kernel : TailTest 8 20 ((4/3) * ceiling 7))
    have hrmem : r ∈ [11, 13, 17, 19] := by
      interval_cases r <;> first | decide | norm_num at hrprime
    have hshi := head_le ha hcard (pre := [3, 7, r]) hs
      (prefix3qr hv3 (secondIndex_bound (n := n) (q := 7) (by decide)) hrprime.two_le)
      (fourthSevenTest hrmem (n.factorization 7 == 1))
    have hval := exponentCap ha hn hcard hs hv3 (by decide +kernel : SizeTest 7 11)
    have hsix : (t :: ps).length = 6 :=
      tailLength hcard (pre := [3, 7, r, s]) hs
    have hrsq (he : r = 19) : 2 ≤ n.factorization 7 := by
      subst r
      have hepos : 0 < n.factorization 7 := valuation_pos ha.pos.ne' hs (by simp)
      by_contra! hlt
      have heq : n.factorization 7 = 1 := by omega
      rw [heq] at hshi
      change s ≤ 19 at hshi
      omega
    exact h7 n r s (t :: ps) hn ho ha hprim hv3 hs hsix hrmem hshi hval hrsq
  · have hrle := head_le ha hcard (pre := [3, 11]) hs
      (prefix3q hv3 (powerIndex_le_ceiling (by decide : 2 ≤ 11) (n.factorization 11)))
      (by decide +kernel : TailTest 8 14 ((4/3) * ceiling 11))
    have hr : r = 13 := by interval_cases r <;> first | decide | norm_num at hrprime
    subst r
    have hpre := prefix3qr hv3
      (powerIndex_le_ceiling (by decide : 2 ≤ 11) (n.factorization 11)) (by decide : 2 ≤ 13)
    have hshi := head_le ha hcard (pre := [3, 11, 13]) hs hpre
      (by decide +kernel : TailTest 7 20 ((4/3) * ceiling 11 * ceiling 13))
    have hscases : s = 17 ∨ s = 19 := by
      interval_cases s <;> first | decide | norm_num at hsprime
    have hval := exponentCap ha hn hcard hs hv3 (by decide +kernel : SizeTest 11 9)
    have hlen : ps.length = 5 := tailLength hcard hs
    refine ElevenCertificate.close ⟨hn, ha, hprim⟩ ho hv3 hs hlen ?_ hval
    rcases hscases with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have hthi := head_le ha hcard (pre := [3, 11, 13, 17]) hs
        (by
          rw [show (4/3 : ℚ) * ceiling 11 * ceiling 13 * ceiling 17 =
              (4/3) * (ceiling 11 * (ceiling 13 * ceiling 17)) by ring]
          apply consIndexBound _ (consIndexBound (powerIndex_le_ceiling (by decide) _)
            (consIndexBound (powerIndex_le_ceiling (by decide) _) (by
              simpa [indexProd] using (powerIndex_le_ceiling (by decide : 2 ≤ 17)
                (n.factorization 17)))))
          rw [hv3]
          decide +kernel)
        (by decide +kernel : TailTest 6 24 ((4/3) * ceiling 11 * ceiling 13 * ceiling 17))
      interval_cases t <;> first | decide | norm_num at htprime
    · right
      refine ⟨rfl, ?_⟩
      have hthi := head_le ha hcard (pre := [3, 11, 13, 19]) hs
        (by
          rw [show (4/3 : ℚ) * ceiling 11 * ceiling 13 * ceiling 19 =
              (4/3) * (ceiling 11 * (ceiling 13 * ceiling 19)) by ring]
          apply consIndexBound _ (consIndexBound (powerIndex_le_ceiling (by decide) _)
            (consIndexBound (powerIndex_le_ceiling (by decide) _) (by
              simpa [indexProd] using (powerIndex_le_ceiling (by decide : 2 ≤ 19)
                (n.factorization 19)))))
          rw [hv3]
          decide +kernel)
        (by decide +kernel : TailTest 6 24 ((4/3) * ceiling 11 * ceiling 13 * ceiling 19))
      interval_cases t <;> first | decide | norm_num at htprime

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R1_H1_R1
