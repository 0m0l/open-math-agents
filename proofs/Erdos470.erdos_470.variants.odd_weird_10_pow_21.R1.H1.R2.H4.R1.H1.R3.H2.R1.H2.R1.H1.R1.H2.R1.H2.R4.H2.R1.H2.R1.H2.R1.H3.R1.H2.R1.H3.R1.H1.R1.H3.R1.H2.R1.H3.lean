import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime

open scoped BigOperators
open ArithmeticFunction

namespace OMA.E470_2693

private def A : ℕ := 305902165335
private def S : ℕ := 611759554560
private def D : ℕ := 44776110
private def U0 : ℕ := 79
private def U_A : ℕ := 305857389194
private def baseList : List ℕ := [
  1, 3, 5, 13, 15, 19, 23, 31
]
private def tailList : List ℕ := [
  39, 43, 57, 65, 69, 93, 95, 115, 129, 155, 195, 215,
  247, 285, 299, 345, 403, 437, 465, 559, 589, 645, 713, 741,
  817, 897, 989, 1209, 1235, 1311, 1333, 1495, 1677, 1767, 2015, 2139,
  2185, 2451, 2693, 2795, 2945, 2967, 3565, 3705, 3999, 4085, 4485, 4945,
  5681, 6045, 6555, 6665, 7657, 8079, 8385, 8835, 9269, 10621, 10695, 12255,
  12857, 13465, 13547, 14835, 17043, 17329, 18791, 19995, 22971, 25327, 27807, 28405,
  30659, 31863, 35009, 38285, 38571, 40395, 40641, 46345, 51167, 51987, 53105, 56373,
  61939, 64285, 67735, 75981, 83483, 85215, 86645, 91977, 93955, 105027, 114855, 115799,
  126635, 139035, 153295, 153501, 159315, 175045, 176111, 185817, 192855, 203205, 244283, 250449,
  255835, 259935, 281865, 309695, 329251, 347397, 379905, 398567, 417415, 459885, 525135, 528333,
  578995, 582521, 665171, 732849, 767505, 805207, 880555, 929085, 987753, 1085279, 1176841, 1195701,
  1221415, 1252245, 1505387, 1586177, 1646255, 1736985, 1747563, 1920109, 1992835, 1995513, 2200181, 2415621,
  2641665, 2663377, 2912605, 3255837, 3325855, 3530523, 3589769, 3664245, 4026035, 4516161, 4758531, 4938765,
  5426395, 5760327, 5884205, 5978505, 6600543, 7526935, 7572773, 7930885, 7990131, 8737815, 9600545, 9977565,
  10769307, 11000905, 12078105, 13316885, 15298933, 16279185, 17652615, 17948845, 20620301, 22580805, 22718319, 23792655,
  24961417, 28602353, 28801635, 33002715, 34623901, 36482071, 37863865, 39950655, 45896799, 46666997, 50604163, 53846535,
  61860903, 68205611, 74884251, 76494665, 82564687, 85807059, 103101505, 103871703, 109446213, 113591595, 124807085, 140000991,
  143011765, 151812489, 173119505, 182410355, 204616833, 229483995, 233334985, 247694061, 253020815, 309304515, 341028055, 374421255,
  412823435, 429035295, 474266923, 519358515, 547231065, 657854119, 700004955, 759062445, 886672943, 1023084165, 1073340931, 1238470305,
  1422800769, 1568729053, 1973562357, 2371334615, 2660018829, 3220022793, 3289270595, 4433364715, 4706187159, 5366704655, 7114003845, 7843645265,
  9867811785, 13300094145, 16100113965, 20393477689, 23530935795, 61180433067, 101967388445
]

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

private theorem base_nodup : baseList.Nodup := by decide +kernel
private theorem base_dvd : baseList.all (fun d => A % d == 0) = true := by decide +kernel
private theorem base_cov_bool : (List.range' 31 (U0 - 31 + 1)).all (fun x => (subsetMask baseList).testBit x) = true := by decide +kernel

private lemma base_cov (x : ℕ) (h1 : 31 ≤ x) (h2 : x ≤ U0) :
    isSubsetSum baseList.toFinset x := by
  have hmem : x ∈ List.range' 31 (U0 - 31 + 1) := by
    rw [List.mem_range'_1]
    exact ⟨h1, by unfold U0 at *; omega⟩
  exact subsetMask_sound baseList base_nodup x (List.all_eq_true.mp base_cov_bool x hmem)

private lemma grow_interval {T : Finset ℕ} {L U d : ℕ} (hLU : L ≤ U)
    (hcov : ∀ x, L ≤ x → x ≤ U → isSubsetSum T x)
    (hd : d ∉ T) (hd_le : d ≤ U - L + 1) :
    ∀ x, L ≤ x → x ≤ U + d → isSubsetSum (insert d T) x := by
  intro x hxL hxU
  by_cases hle : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d T) (hcov x hxL hle)
  · obtain ⟨s, hs, hsum⟩ := hcov (x - d) (by omega) (by omega)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert (fun hmem => hd (hs hmem)), hsum]
    omega

private def checkGrow (L U : ℕ) : List ℕ → ℕ → Bool
  | [], target => U == target
  | d :: ds, target => (d ≤ U - L + 1) && checkGrow L (U + d) ds target

private lemma checkGrow_sound (L U : ℕ) (ds : List ℕ) (target : ℕ) (T : Finset ℕ)
    (hLU : L ≤ U) (hnd : ds.Nodup) (hdisj : ∀ d ∈ ds, d ∉ T)
    (hcov : ∀ x, L ≤ x → x ≤ U → isSubsetSum T x)
    (hchk : checkGrow L U ds target = true) :
    ∀ x, L ≤ x → x ≤ target → isSubsetSum (T ∪ ds.toFinset) x := by
  induction ds generalizing U T with
  | nil =>
    simp only [checkGrow, beq_iff_eq] at hchk
    subst hchk
    simpa using hcov
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [checkGrow, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hd_not : d ∉ T := hdisj d (by simp)
    have hcov' := grow_interval hLU hcov hd_not hchk.1
    have hdisj' : ∀ z ∈ ds, z ∉ insert d T := by
      intro z hz
      rw [Finset.mem_insert]
      push Not
      exact ⟨fun h => hnd.1 (h ▸ hz), hdisj z (by simp [hz])⟩
    have hres := ih (U + d) (insert d T) (by omega) hnd.2 hdisj' hcov' hchk.2
    intro x hxL hxT
    have heq : insert d T ∪ ds.toFinset = T ∪ (d :: ds).toFinset := by
      ext z; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    rw [← heq]
    exact hres x hxL hxT

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictSorted (b :: rest)

private lemma isStrictSorted_chain : ∀ l : List ℕ, isStrictSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp := isStrictSorted_chain (b :: rest) h.2
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨?_, List.pairwise_cons.mpr hp⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (hp.1 x hx)

private theorem full_sorted : isStrictSorted (baseList ++ tailList) = true := by decide +kernel
private theorem full_nodup : (baseList ++ tailList).Nodup :=
  (isStrictSorted_chain _ full_sorted).imp (fun h => ne_of_lt h)
private theorem tail_dvd : tailList.all (fun d => A % d == 0) = true := by decide +kernel
private theorem grow_ok : checkGrow 31 U0 tailList U_A = true := by decide +kernel

private lemma A_divisors_cov (x : ℕ) (h1 : 31 ≤ x) (h2 : x ≤ U_A) :
    isSubsetSum A.divisors x := by
  have hnd : tailList.Nodup := (List.nodup_append.mp full_nodup).2.1
  have hdisj : ∀ d ∈ tailList, d ∉ baseList.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp full_nodup).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov := checkGrow_sound 31 U0 tailList U_A baseList.toFinset (by decide) hnd hdisj base_cov grow_ok x h1 h2
  refine isSubsetSum_mono ?_ hcov
  intro d hd
  rw [Nat.mem_divisors]
  refine ⟨?_, by decide⟩
  rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset] at hd
  rcases hd with hb | ht
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp base_dvd d hb))
  · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp tail_dvd d ht))

private lemma lift_prime {B p L U : ℕ} (hB : 0 < B) (hp : p.Prime) (hndvd : ¬ p ∣ B)
    (hL : 1 ≤ L) (hfit : L * (p + 1) ≤ U + 1)
    (hcov : ∀ x, L ≤ x → x ≤ U → isSubsetSum B.divisors x) :
    ∀ x, L ≤ x → x ≤ U * (p + 1) → isSubsetSum (B * p).divisors x := by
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
    have hpy_le : p * y ≤ x - L := by
      calc p * y ≤ p * ((x - L) / p) := Nat.mul_le_mul_left p (min_le_right _ _)
        _ ≤ x - L := Nat.mul_div_le (x - L) p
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
        have hr_eq : r = L + (x - L) % p := by
          dsimp only [r]; rw [hy_eq]; omega
        nlinarith
    have hsum_eq : r + p * y = x := by omega
    rw [← hsum_eq]
    exact isSubsetSum_mono hsub
      (isSubsetSum_add_disj hdisj (hcov r hrL hrU) (isSubsetSum_image_mul hp.pos (hcov y hyL hyU)))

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

private lemma sigma_mul {a b : ℕ} (h : Nat.Coprime a b) : sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  ring

private lemma sigma_one_prime_sq {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 2) = 1 + p + p ^ 2 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma sigma_one_prime_cube {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 3) = 1 + p + p ^ 2 + p ^ 3 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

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

private lemma sigma_A : sigma 1 A = S := by
  have hA : A = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 := by decide +kernel
  have hS : S = 611759554560 := rfl
  rw [hA, hS]
  repeat rw [sigma_mul (by decide +kernel)]
  have hp3 : sigma 1 3 = 4 := sigma_one_prime (by norm_num)
  have hp5 : sigma 1 5 = 6 := sigma_one_prime (by norm_num)
  have hp13 : sigma 1 13 = 14 := sigma_one_prime (by norm_num)
  have hp19 : sigma 1 19 = 20 := sigma_one_prime (by norm_num)
  have hp23 : sigma 1 23 = 24 := sigma_one_prime (by norm_num)
  have hp31 : sigma 1 31 = 32 := sigma_one_prime (by norm_num)
  have hp43 : sigma 1 43 = 44 := sigma_one_prime (by norm_num)
  have hp2693 : sigma 1 2693 = 2694 := sigma_one_prime (by norm_num)
  rw [hp3, hp5, hp13, hp19, hp23, hp31, hp43, hp2693]
  try norm_num

private lemma sigma_bump_2693 : sigma 1 (3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ 2) = 1647468707512320 := by
  repeat rw [sigma_mul (by decide +kernel)]
  rw [sigma_one_prime_sq (by norm_num : Nat.Prime 2693)]
  have hp3 : sigma 1 3 = 4 := sigma_one_prime (by norm_num)
  have hp5 : sigma 1 5 = 6 := sigma_one_prime (by norm_num)
  have hp13 : sigma 1 13 = 14 := sigma_one_prime (by norm_num)
  have hp19 : sigma 1 19 = 20 := sigma_one_prime (by norm_num)
  have hp23 : sigma 1 23 = 24 := sigma_one_prime (by norm_num)
  have hp31 : sigma 1 31 = 32 := sigma_one_prime (by norm_num)
  have hp43 : sigma 1 43 = 44 := sigma_one_prime (by norm_num)
  rw [hp3, hp5, hp13, hp19, hp23, hp31, hp43]
  norm_num

private lemma not_dvd_A_expr {p : ℕ} (hp : p.Prime) (hgt : 2693 < p) : ¬ p ∣ (3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693) := by
  intro hd
  simp only [hp.dvd_mul] at hd
  rcases hd with (((((((h_3 | h_5) | h_13) | h_19) | h_23) | h_31) | h_43) | h_2693)
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp h_3; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h_5; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)).mp h_13; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19)).mp h_19; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23)).mp h_23; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31)).mp h_31; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 43)).mp h_43; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2693)).mp h_2693; omega
private lemma not_dvd_A {p : ℕ} (hp : p.Prime) (hgt : 2693 < p) : ¬ p ∣ A := by
  have hA : A = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 := by decide +kernel
  rw [hA]
  exact not_dvd_A_expr hp hgt

private lemma not_dvd_bump_2693 {p : ℕ} (hp : p.Prime) (hgt : 2693 < p) : ¬ p ∣ (3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ 2) := by
  intro hd
  simp only [hp.dvd_mul] at hd
  rcases hd with (((((((h_3 | h_5) | h_13) | h_19) | h_23) | h_31) | h_43) | h_2693)
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)).mp h_3; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h_5; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)).mp h_13; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19)).mp h_19; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 23)).mp h_23; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 31)).mp h_31; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 43)).mp h_43; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2693)).mp (hp.dvd_of_dvd_pow h_2693); omega

private theorem even_lt_L_bool :
    (List.range' 1 15).all (fun t =>
      ([2, 10, 12, 30] : List ℕ).any (fun y => y == 2 * t) || (subsetMask baseList).testBit (2 * t)) = true := by
  decide +kernel

private lemma even_lt_L_cases (x : ℕ) (hx_pos : 0 < x) (hx_lt : x < 31) (hx_even : Even x) :
    x ∈ ([2, 10, 12, 30] : List ℕ) ∨ isSubsetSum A.divisors x := by
  rcases hx_even with ⟨t, ht⟩
  have ht_mem : t ∈ List.range' 1 15 := by
    rw [List.mem_range'_1]
    omega
  have h := List.all_eq_true.mp even_lt_L_bool t ht_mem
  rw [Bool.or_eq_true] at h
  have hx_eq : x = 2 * t := by omega
  rw [hx_eq]
  rcases h with hmem | hbit
  · left
    obtain ⟨y, hy_mem, hy_eq⟩ := List.any_eq_true.mp hmem
    rw [beq_iff_eq] at hy_eq
    subst hy_eq
    exact hy_mem
  · right
    have hsub : baseList.toFinset ⊆ A.divisors := by
      intro d hd
      rw [Nat.mem_divisors]
      exact ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp base_dvd d (List.mem_toFinset.mp hd))), by decide⟩
    exact isSubsetSum_mono hsub (subsetMask_sound baseList base_nodup (2 * t) hbit)

private def checkP (k : ℕ) : Bool :=
  let p := 13663 + 2 * k
  let denom := D * p - S
  ([2, 10, 12, 30] : List ℕ).all fun E =>
    let num := S * (p + 1) - E
    (num % denom != 0) ||
      let q := num / denom
      decide (q ≤ p) || decide (A * p * q ≥ 10 ^ 21)

private theorem no_hits : (List.range 6832).all checkP = true := by decide +kernel

private theorem close_exact {p q a b : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hp_ge0 : 2695 ≤ p)
    (hq : q.Prime) (hq_ge : p + 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hbound : A * p ^ a * q ^ b < 10 ^ 21)
    (hweird : (A * p ^ a * q ^ b).Weird)
    (hprim : ∀ d ∈ (A * p ^ a * q ^ b).properDivisors, d.Deficient) : False := by
  set n := A * p ^ a * q ^ b
  have hn_A : n = A * p ^ a * q ^ b := rfl
  have hp_pow : 2695 ≤ p ^ a := le_trans hp_ge0 (Nat.le_self_pow (by omega) p)
  have hq_pow : 2697 ≤ q ^ b := le_trans (by omega) (Nat.le_self_pow (by omega) q)
  have hp_ndvd : ¬ p ∣ A := not_dvd_A hp (by omega)
  have hcop1 : Nat.Coprime A p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  have hp_ge : 13663 ≤ p := by
    have hpa : p ^ a = p * p ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
    have hn_eq : n = A * p * (p ^ (a - 1) * q ^ b) := by rw [hn_A, hpa]; ring
    have hdvd : A * p ∣ n := ⟨_, hn_eq⟩
    have hlt : A * p < n := by
      have hk : 2697 ≤ p ^ (a - 1) * q ^ b := by
        have h1 : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
        calc 2697 = 1 * 2697 := by ring
          _ ≤ p ^ (a - 1) * q ^ b := Nat.mul_le_mul h1 hq_pow
      have hmul : (A * p) * 2697 ≤ n := hn_eq ▸ Nat.mul_le_mul_left _ hk
      have hpos : 0 < A * p := Nat.mul_pos (by decide) hp.pos
      omega
    have hs := sigma_lt_two_of_proper_dvd hprim hdvd hlt
    rw [sigma_mul hcop1, sigma_A, sigma_one_prime hp] at hs
    have hA_val : A = 305902165335 := rfl
    have hS_val : S = 611759554560 := rfl
    rw [hA_val, hS_val] at hs
    rcases hp_odd with ⟨m, hm⟩
    omega
  have ha1 : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have h1 : 13663 ^ 2 ≤ p ^ a :=
      le_trans (Nat.pow_le_pow_left hp_ge 2) (Nat.pow_le_pow_right hp.pos ha2)
    have h2 : 13665 ≤ q ^ b :=
      le_trans (by omega) (Nat.le_self_pow (by omega) q)
    have h3 : A * 13663 ^ 2 * 13665 ≤ n := by
      rw [hn_A]; exact Nat.mul_le_mul (Nat.mul_le_mul_left A h1) h2
    have h4 : 10 ^ 21 ≤ A * 13663 ^ 2 * 13665 := by decide +kernel
    omega
  have hb1 : b = 1 := by
    by_contra hne
    have hb2 : 2 ≤ b := by omega
    have h1 : 13663 ≤ p ^ a := le_trans hp_ge (Nat.le_self_pow (by omega) p)
    have h2 : 13665 ^ 2 ≤ q ^ b :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hq.pos hb2)
    have h3 : A * 13663 * 13665 ^ 2 ≤ n := by
      rw [hn_A]; exact Nat.mul_le_mul (Nat.mul_le_mul_left A h1) h2
    have h4 : 10 ^ 21 ≤ A * 13663 * 13665 ^ 2 := by decide +kernel
    omega
  subst ha1; subst hb1
  have hn_eq : n = A * p * q := by rw [hn_A]; ring
  have hn_pos : 0 < n := by
    rw [hn_eq]; exact Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos
  have hq_ndvd_A : ¬ q ∣ A := not_dvd_A hq (by omega)
  have hq_ndvd_p : ¬ q ∣ p := fun h => by have := Nat.le_of_dvd hp.pos h; omega
  have hq_ndvd_Ap : ¬ q ∣ A * p := fun h => (hq.dvd_mul.mp h).elim hq_ndvd_A hq_ndvd_p
  have hcop2 : Nat.Coprime (A * p) q := (hq.coprime_iff_not_dvd.mpr hq_ndvd_Ap).symm
  have hsig : ∑ d ∈ n.divisors, d = S * (p + 1) * (q + 1) := by
    rw [← sigma_one_apply, hn_eq]
    rw [sigma_mul hcop2, sigma_mul hcop1, sigma_A, sigma_one_prime hp, sigma_one_prime hq]
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 := sum_properDivisors_add_self n hn_pos
    have h2 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hsum_lt : ∑ d ∈ n.divisors, d < 3 * n := by
    rw [hsig, hn_eq]
    have hS : S < 2 * A := by decide
    have hA_pos : 0 < A := by decide
    have hpq : 2 * ((p + 1) * (q + 1)) < 3 * (p * q) := by nlinarith only [hp_ge, hq_ge]
    have hmul1 : S * ((p + 1) * (q + 1)) ≤ (2 * A) * ((p + 1) * (q + 1)) :=
      Nat.mul_le_mul_right _ (le_of_lt hS)
    have hmul2 : A * (2 * ((p + 1) * (q + 1))) < A * (3 * (p * q)) :=
      Nat.mul_lt_mul_of_pos_left hpq hA_pos
    linarith only [hmul1, hmul2]
  set E : ℕ := (∑ d ∈ n.divisors, d) - 2 * n
  have hE_pos : 0 < E := by omega
  have hE_eq : 2 * n + E = S * (p + 1) * (q + 1) := by omega
  have hE_even : Even E := by
    have h2S : 2 ∣ S := by decide
    rcases h2S with ⟨k, hk⟩
    have h2lhs : 2 ∣ S * (p + 1) * (q + 1) := ⟨k * (p + 1) * (q + 1), by rw [hk]; ring⟩
    rcases h2lhs with ⟨m, hm⟩
    exact ⟨m - n, by omega⟩
  have hD_def : 2 * A = S + D := by decide
  have hdp_gt : S < D * p := by
    have h1 : S < D * 13663 := by decide
    have h2 : D * 13663 ≤ D * p := Nat.mul_le_mul_left D hp_ge
    omega
  have h_ident : (D * p - S) * q + E = S * (p + 1) := by
    have h1 : S * (p + 1) * (q + 1) = (S + D) * p * q + E := by
      rw [← hD_def]; rw [hn_eq] at hE_eq; linarith only [hE_eq]
    zify [le_of_lt hdp_gt]
    zify at h1
    linarith only [h1]
  have hp_le : p ≤ 27325 := by
    by_contra! hgt
    have h1 : (D * p - S) * (p + 2) ≤ (D * p - S) * q := Nat.mul_le_mul_left _ hq_ge
    have h2 : (D * p - S) * (p + 2) ≤ S * (p + 1) := by omega
    have h3 : D * p * (p + 2) ≤ S * (p + 1) + S * (p + 2) := by
      zify [le_of_lt hdp_gt] at h2
      zify
      linarith only [h2]
    have hD_val : D = 44776110 := rfl
    have hS_val : S = 611759554560 := rfl
    rw [hD_val, hS_val] at h3
    nlinarith only [h3, hgt]
  have hq_le : q ≤ 239261 := by
    by_contra! hgt
    have h1 : A * 13663 * 239262 ≤ A * p * q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A hp_ge) (by omega)
    have h2 : 10 ^ 21 ≤ A * 13663 * 239262 := by decide +kernel
    rw [hn_eq] at hbound
    omega
  have hcov_Ap : ∀ x, 31 ≤ x → x ≤ U_A * (p + 1) → isSubsetSum (A * p).divisors x :=
    lift_prime (by decide) hp hp_ndvd (by decide) (by
      have hU : U_A = 305857389194 := rfl
      omega) A_divisors_cov
  have hcov_n : ∀ x, 31 ≤ x → x ≤ U_A * (p + 1) * (q + 1) → isSubsetSum n.divisors x := by
    rw [hn_eq]
    refine lift_prime (Nat.mul_pos (by decide) hp.pos) hq hq_ndvd_Ap (by decide) ?_ hcov_Ap
    have h1 : 31 * (q + 1) ≤ 31 * (239261 + 1) := Nat.mul_le_mul_left 31 (by omega)
    have h2 : 31 * (239261 + 1) ≤ U_A * (13663 + 1) := by decide +kernel
    have h3 : U_A * (13663 + 1) ≤ U_A * (p + 1) := Nat.mul_le_mul_left U_A (by omega)
    omega
  have hE_ltL : E < 31 := by
    by_contra! hge
    have hE_le : E ≤ U_A * (p + 1) * (q + 1) := by
      have hE1 : E ≤ S * (p + 1) := by omega
      have hS3 : S ≤ U_A * 3 := by decide +kernel
      calc E ≤ S * (p + 1) := hE1
        _ ≤ (U_A * 3) * (p + 1) := Nat.mul_le_mul_right _ hS3
        _ = U_A * (p + 1) * 3 := by ring
        _ ≤ U_A * (p + 1) * (q + 1) := Nat.mul_le_mul_left _ (by omega)
    exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt (hcov_n E hge hE_le)
  have hE_mem : E ∈ ([2, 10, 12, 30] : List ℕ) := by
    rcases even_lt_L_cases E hE_pos hE_ltL hE_even with hmem | hsub
    · exact hmem
    · exfalso
      have hA_sub_n : A.divisors ⊆ n.divisors := by
        intro d hd
        rw [Nat.mem_divisors] at hd ⊢
        exact ⟨dvd_trans hd.1 (by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right A p) q),
          Nat.ne_of_gt hn_pos⟩
      exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt (isSubsetSum_mono hA_sub_n hsub)
  obtain ⟨m, hm⟩ := hp_odd
  set k : ℕ := (p - 13663) / 2
  have hp_eq : p = 13663 + 2 * k := by omega
  have hk_lt : k < 6832 := by omega
  have hchk := List.all_eq_true.mp no_hits k (List.mem_range.mpr hk_lt)
  unfold checkP at hchk
  rw [← hp_eq] at hchk
  have hchkE := List.all_eq_true.mp hchk E hE_mem
  have hdenom_pos : 0 < D * p - S := by omega
  have hnum_eq : S * (p + 1) - E = (D * p - S) * q := by omega
  have hmod0 : (S * (p + 1) - E) % (D * p - S) = 0 := by
    rw [hnum_eq, Nat.mul_mod_right]
  have hdiv_eq : (S * (p + 1) - E) / (D * p - S) = q := by
    rw [hnum_eq, Nat.mul_div_cancel_left q hdenom_pos]
  simp only [hmod0, bne_self_eq_false, Bool.false_or, hdiv_eq, Bool.or_eq_true,
    decide_eq_true_eq] at hchkE
  rcases hchkE with hle | hge
  · omega
  · rw [hn_eq] at hbound; exact absurd hbound (not_lt.mpr hge)

private theorem close_case (e_2693 : ℕ) (he_2693_ge : 1 ≤ e_2693) {p q a b : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hp_ge0 : 2695 ≤ p)
    (hq : q.Prime) (hq_ge : p + 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hbound : 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ e_2693 * p ^ a * q ^ b < 10 ^ 21)
    (hweird : (3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ e_2693 * p ^ a * q ^ b).Weird)
    (hprim : ∀ d ∈ (3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ e_2693 * p ^ a * q ^ b).properDivisors, d.Deficient) : False := by
  set n := 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ e_2693 * p ^ a * q ^ b
  have hp_pow : 2695 ≤ p ^ a := le_trans hp_ge0 (Nat.le_self_pow (by omega) p)
  have hq_pow : 2697 ≤ q ^ b := le_trans (by omega) (Nat.le_self_pow (by omega) q)
  have he_2693_le : e_2693 ≤ 2 := by
    by_contra! hgt
    have hpow : 2693 ^ 3 ≤ 2693 ^ e_2693 := Nat.pow_le_pow_right (by decide) hgt
    have hmul : 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ 3 * 2695 * 2697 ≤ n := by
      dsimp only [n]
      have hpref : 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ 3 ≤ 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ e_2693 := by
        gcongr
      exact Nat.mul_le_mul (Nat.mul_le_mul hpref hp_pow) hq_pow
    have hbig : 10 ^ 21 ≤ 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ 3 * 2695 * 2697 := by norm_num
    omega
  have he_2693_eq : e_2693 = 1 := by
    by_contra hne
    have h2 : e_2693 = 2 := by omega
    subst h2
    set A2 := 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 ^ 2
    have hn_eq : n = A2 * p * (p ^ (a - 1) * q ^ b) := by
      have hpa : p ^ a = p * p ^ (a - 1) := by conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ']
      dsimp only [n, A2]; rw [hpa]; ring
    have hdvd : A2 * p ∣ n := ⟨_, hn_eq⟩
    have hlt : A2 * p < n := by
      have hk : 2697 ≤ p ^ (a - 1) * q ^ b := by
        have h1 : 1 ≤ p ^ (a - 1) := Nat.one_le_pow _ _ hp.pos
        calc 2697 = 1 * 2697 := by ring
          _ ≤ p ^ (a - 1) * q ^ b := Nat.mul_le_mul h1 hq_pow
      have hmul : (A2 * p) * 2697 ≤ n := hn_eq ▸ Nat.mul_le_mul_left _ hk
      have hpos : 0 < A2 * p := Nat.mul_pos (by dsimp only [A2]; norm_num) hp.pos
      omega
    have hs := sigma_lt_two_of_proper_dvd hprim hdvd hlt
    have hcop : Nat.Coprime A2 p := (hp.coprime_iff_not_dvd.mpr (not_dvd_bump_2693 hp (by omega))).symm
    rw [sigma_mul hcop, show sigma 1 A2 = 1647468707512320 from sigma_bump_2693, sigma_one_prime hp] at hs
    have hp_big : 13689 ≤ p := by
      have hA2_val : A2 = 823794531247155 := by dsimp only [A2]; norm_num
      rw [hA2_val] at hs
      rcases hp_odd with ⟨m, hm⟩
      omega
    have hp_pow2 : 13689 ≤ p ^ a := le_trans hp_big (Nat.le_self_pow (by omega) p)
    have hq_pow2 : 13691 ≤ q ^ b := le_trans (by omega) (Nat.le_self_pow (by omega) q)
    have hmul : A2 * 13689 * 13691 ≤ n := by
      have : n = A2 * p ^ a * q ^ b := by dsimp only [n, A2]; try simp only [pow_one]
      rw [this]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left A2 hp_pow2) hq_pow2
    have hbig : 10 ^ 21 ≤ A2 * 13689 * 13691 := by dsimp only [A2]; norm_num
    omega
  subst he_2693_eq
  have hn_A : n = A * p ^ a * q ^ b := by
    have hA : A = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2693 := by decide +kernel
    dsimp only [n]; rw [hA]; try simp only [pow_one]
  rw [hn_A] at hbound hweird hprim
  exact close_exact hp hp_odd hp_ge0 hq hq_ge ha hb hbound hweird hprim
end OMA.E470_2693

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird hprim
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx0_1, hx0_2, hx0_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx1_1, hx1_2, hx1_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p13, e13⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx2_1, hx2_2, hx2_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p19, e19⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx3_1, hx3_2, hx3_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p23, e23⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx4_1, hx4_2, hx4_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p31, e31⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx5_1, hx5_2, hx5_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p43, e43⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx6_1, hx6_2, hx6_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p2693, e2693⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx7_1, hx7_2, hx7_eq⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩
  swap
  · exact absurd hxs (by simp)
  rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨_, _⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · rcases y1 with ⟨p, a⟩
    rcases y2 with ⟨q, b⟩
    dsimp only at *
    subst hx0_1
    have hx0_e : e3 = 1 := (hx0_eq rfl).symm
    subst hx0_e
    subst hx1_1
    have hx1_e : e5 = 1 := (hx1_eq rfl).symm
    subst hx1_e
    subst hx2_1
    have hx2_e : e13 = 1 := (hx2_eq rfl).symm
    subst hx2_e
    subst hx3_1
    have hx3_e : e19 = 1 := (hx3_eq rfl).symm
    subst hx3_e
    subst hx4_1
    have hx4_e : e23 = 1 := (hx4_eq rfl).symm
    subst hx4_e
    subst hx5_1
    have hx5_e : e31 = 1 := (hx5_eq rfl).symm
    subst hx5_e
    subst hx6_1
    have hx6_e : e43 = 1 := (hx6_eq rfl).symm
    subst hx6_e
    subst hx7_1
    rcases hys with ⟨hp_ge, _, hp_pr, hp_odd, ha_pos, hq_ge, _, hq_pr, _, hb_pos, _⟩
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one, ← mul_assoc] at hbound hweird hprim
    exact OMA.E470_2693.close_case e2693 hx7_2 hp_pr hp_odd hp_ge hq_pr hq_ge ha_pos hb_pos hbound hweird hprim
  · simp at hlen
