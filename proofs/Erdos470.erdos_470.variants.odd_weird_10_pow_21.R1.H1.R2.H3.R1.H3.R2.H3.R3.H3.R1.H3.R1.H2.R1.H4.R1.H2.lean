import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic

open scoped BigOperators
open ArithmeticFunction

namespace OMA.E470_104955

private def A : ℕ := 12311271525
private def S : ℕ := 24622285184
private def D : ℕ := 257866
private def U0 : ℕ := 82
private def U_A : ℕ := 12311013641
private def baseList : List ℕ := [
  1, 3, 5, 7, 15, 21, 23, 25
]
private def tailList : List ℕ := [
  35, 69, 75, 97, 105, 115, 161, 175, 291, 345, 457, 483,
  485, 525, 529, 575, 679, 805, 1371, 1455, 1587, 1725, 2037, 2231,
  2285, 2415, 2425, 2645, 3199, 3395, 3703, 4025, 6693, 6855, 7275, 7935,
  9597, 10185, 10511, 11109, 11155, 11425, 12075, 13225, 15617, 15995, 16975, 18515,
  31533, 33465, 34275, 39675, 44329, 46851, 47985, 50925, 51313, 52555, 55545, 55775,
  73577, 78085, 79975, 92575, 132987, 153939, 157665, 167325, 220731, 221645, 234255, 239925,
  241753, 256565, 262775, 277725, 310303, 359191, 367885, 390425, 664935, 725259, 769695, 788325,
  930909, 1019567, 1077573, 1103655, 1108225, 1171275, 1208765, 1282825, 1551515, 1692271, 1795955, 1839425,
  3058701, 3324675, 3626295, 3848475, 4654545, 5076813, 5097835, 5387865, 5518275, 6043825, 7136969, 7757575,
  8461355, 8979775, 15293505, 18131475, 21410907, 23272725, 23450041, 25384065, 25489175, 26939325, 35684845, 42306775,
  70350123, 76467525, 107054535, 117250205, 126920325, 164150287, 178424225, 351750615, 492450861, 535272675, 586251025, 820751435,
  1758753075, 2462254305, 4103757175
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
private theorem base_cov_bool : (List.range' 18 (U0 - 18 + 1)).all (fun x => (subsetMask baseList).testBit x) = true := by decide +kernel

private lemma base_cov (x : ℕ) (h1 : 18 ≤ x) (h2 : x ≤ U0) :
    isSubsetSum baseList.toFinset x := by
  have hmem : x ∈ List.range' 18 (U0 - 18 + 1) := by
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
private theorem grow_ok : checkGrow 18 U0 tailList U_A = true := by decide +kernel

private lemma A_divisors_cov (x : ℕ) (h1 : 18 ≤ x) (h2 : x ≤ U_A) :
    isSubsetSum A.divisors x := by
  have hnd : tailList.Nodup := (List.nodup_append.mp full_nodup).2.1
  have hdisj : ∀ d ∈ tailList, d ∉ baseList.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp full_nodup).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov := checkGrow_sound 18 U0 tailList U_A baseList.toFinset (by decide) hnd hdisj base_cov grow_ok x h1 h2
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

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm]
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

private lemma sigma_A : sigma 1 A = S := by
  have hA : A = 3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457 := by decide +kernel
  rw [hA]
  repeat rw [isMultiplicative_sigma.map_mul_of_coprime (by decide +kernel)]
  rw [sigma_one_apply_prime_pow (by decide +kernel : Nat.Prime 5), sigma_one_apply_prime_pow (by decide +kernel : Nat.Prime 23)]
  have hp3 : sigma 1 3 = 4 := sigma_one_prime (by decide +kernel)
  have hp7 : sigma 1 7 = 8 := sigma_one_prime (by decide +kernel)
  have hp97 : sigma 1 97 = 98 := sigma_one_prime (by decide +kernel)
  have hp457 : sigma 1 457 = 458 := sigma_one_prime (by decide +kernel)
  rw [hp3, hp7, hp97, hp457]
  decide +kernel

private lemma not_dvd_A_expr {p : ℕ} (hp : p.Prime) (hgt : 457 < p) : ¬ p ∣ (3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457) := by
  intro hd
  simp only [hp.dvd_mul] at hd
  rcases hd with (((((h_3 | h_5) | h_7) | h_23) | h_97) | h_457)
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel : Nat.Prime 3)).mp h_3; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h_5); omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel : Nat.Prime 7)).mp h_7; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel : Nat.Prime 23)).mp (hp.dvd_of_dvd_pow h_23); omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel : Nat.Prime 97)).mp h_97; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide +kernel : Nat.Prime 457)).mp h_457; omega
private lemma not_dvd_A {p : ℕ} (hp : p.Prime) (hgt : 457 < p) : ¬ p ∣ A := by
  have hA : A = 3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457 := by decide
  rw [hA]
  exact not_dvd_A_expr hp hgt

private lemma small_even_in_A (x : ℕ) (hx : x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 10 ∨ x = 12 ∨ x = 16) :
    isSubsetSum A.divisors x := by
  have hsub : baseList.toFinset ⊆ A.divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    exact ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp base_dvd d (List.mem_toFinset.mp hd))), by decide⟩
  refine isSubsetSum_mono hsub (subsetMask_sound baseList base_nodup x ?_)
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private def checkP (k : ℕ) : Bool :=
  let p := 104955 + 2 * k
  let denom := D * p - S
  ([2, 14] : List ℕ).all fun E =>
    let num := S * (p + 1) - E
    (num % denom != 0) ||
      let q := num / denom
      decide (q ≤ p) || decide (A * p * q ≥ 10 ^ 21)

private theorem no_hits : (List.range 43008).all checkP = true := by decide +kernel

private theorem close_case  {p q a b : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hp_ge0 : 104955 ≤ p)
    (hq : q.Prime) (hq_ge : p + 2 ≤ q) (ha : 0 < a) (hb : 0 < b)
    (hbound : 3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457 * p ^ a * q ^ b < 10 ^ 21)
    (hweird : (3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457 * p ^ a * q ^ b).Weird)
    (hprim : ∀ d ∈ (3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457 * p ^ a * q ^ b).properDivisors, d.Deficient) : False := by
  set n := 3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457 * p ^ a * q ^ b
  have hp_pow : 104955 ≤ p ^ a := le_trans hp_ge0 (Nat.le_self_pow (by omega) p)
  have hq_pow : 104957 ≤ q ^ b := le_trans (by omega) (Nat.le_self_pow (by omega) q)
  have hn_A : n = A * p ^ a * q ^ b := by
    have hA : A = 3 * 5 ^ 2 * 7 * 23 ^ 2 * 97 * 457 := by decide +kernel
    dsimp only [n]; rw [hA]
  have hp_ndvd : ¬ p ∣ A := not_dvd_A hp (by omega)
  have hcop1 : Nat.Coprime A p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  have hp_ge : 104955 ≤ p := by rcases hp_odd with ⟨m, hm⟩; omega
  have ha1 : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have h1 : 104955 ^ 2 ≤ p ^ a :=
      le_trans (Nat.pow_le_pow_left hp_ge 2) (Nat.pow_le_pow_right hp.pos ha2)
    have h2 : 104957 ≤ q ^ b :=
      le_trans (by omega) (Nat.le_self_pow (by omega) q)
    have h3 : A * 104955 ^ 2 * 104957 ≤ n := by
      rw [hn_A]; exact Nat.mul_le_mul (Nat.mul_le_mul_left A h1) h2
    have h4 : 10 ^ 21 ≤ A * 104955 ^ 2 * 104957 := by decide
    omega
  have hb1 : b = 1 := by
    by_contra hne
    have hb2 : 2 ≤ b := by omega
    have h1 : 104955 ≤ p ^ a := le_trans hp_ge (Nat.le_self_pow (by omega) p)
    have h2 : 104957 ^ 2 ≤ q ^ b :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hq.pos hb2)
    have h3 : A * 104955 * 104957 ^ 2 ≤ n := by
      rw [hn_A]; exact Nat.mul_le_mul (Nat.mul_le_mul_left A h1) h2
    have h4 : 10 ^ 21 ≤ A * 104955 * 104957 ^ 2 := by decide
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
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop2,
      isMultiplicative_sigma.map_mul_of_coprime hcop1,
      sigma_A, sigma_one_prime hp, sigma_one_prime hq]
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 := sum_properDivisors_add_self n hn_pos
    have h2 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hsum_lt : ∑ d ∈ n.divisors, d < 3 * n := by
    rw [hsig, hn_eq]
    have hS : S < 2 * A := by decide
    have hA_pos : 0 < A := by decide
    have hpq : 2 * ((p + 1) * (q + 1)) < 3 * (p * q) := by nlinarith
    have hmul1 : S * ((p + 1) * (q + 1)) ≤ (2 * A) * ((p + 1) * (q + 1)) :=
      Nat.mul_le_mul_right _ (le_of_lt hS)
    have hmul2 : A * (2 * ((p + 1) * (q + 1))) < A * (3 * (p * q)) :=
      Nat.mul_lt_mul_of_pos_left hpq hA_pos
    linarith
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
    have : S < D * 104955 := by decide
    have hD_pos : 0 < D := by decide
    nlinarith
  have h_ident : (D * p - S) * q + E = S * (p + 1) := by
    have h1 : S * (p + 1) * (q + 1) = (S + D) * p * q + E := by
      rw [← hD_def]; rw [hn_eq] at hE_eq; linarith
    zify [le_of_lt hdp_gt]
    zify at h1
    linarith
  have hp_le : p ≤ 190969 := by
    by_contra! hgt
    have h1 : (D * p - S) * (p + 2) ≤ (D * p - S) * q := Nat.mul_le_mul_left _ hq_ge
    have h2 : (D * p - S) * (p + 2) ≤ S * (p + 1) := by omega
    have h3 : D * p * (p + 2) ≤ S * (p + 1) + S * (p + 2) := by
      zify [le_of_lt hdp_gt] at h2
      zify
      linarith
    have hD_val : D = 257866 := rfl
    have hS_val : S = 24622285184 := rfl
    rw [hD_val, hS_val] at h3
    nlinarith
  have hq_le : q ≤ 773917 := by
    by_contra! hgt
    have h1 : A * 104955 * 773918 ≤ A * p * q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A hp_ge) (by omega)
    have h2 : 10 ^ 21 ≤ A * 104955 * 773918 := by decide
    rw [hn_eq] at hbound
    omega
  have hcov_Ap : ∀ x, 18 ≤ x → x ≤ U_A * (p + 1) → isSubsetSum (A * p).divisors x :=
    lift_prime (by decide) hp hp_ndvd (by decide) (by
      have hU : U_A = 12311013641 := rfl
      omega) A_divisors_cov
  have hcov_n : ∀ x, 18 ≤ x → x ≤ U_A * (p + 1) * (q + 1) → isSubsetSum n.divisors x := by
    rw [hn_eq]
    exact lift_prime (Nat.mul_pos (by decide) hp.pos) hq hq_ndvd_Ap (by decide) (by
      have hU : U_A = 12311013641 := rfl
      nlinarith) hcov_Ap
  have hE_ltL : E < 18 := by
    by_contra! hge
    have hE_le : E ≤ U_A * (p + 1) * (q + 1) := by
      have hU : U_A = 12311013641 := rfl
      have hS_val : S = 24622285184 := rfl
      have hA_val : A = 12311271525 := rfl
      have h1 : E ≤ S * (p + 1) * (q + 1) := by omega
      nlinarith
    exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt (hcov_n E hge hE_le)
  have hA_sub_n : A.divisors ⊆ n.divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨dvd_trans hd.1 (by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right A p) q),
      Nat.ne_of_gt hn_pos⟩
  have hE_cases : E = 2 ∨ E = 14 := by
    rcases hE_even with ⟨t, ht⟩
    have ht_lt : t ≤ 8 := by omega
    have ht_pos : 1 ≤ t := by omega
    interval_cases t
    · exact Or.inl (by omega)
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inl (by omega))))
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inr (Or.inl (by omega)))))
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inr (Or.inr (Or.inl (by omega))))))
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · exact Or.inr ((by omega))
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega)))))))))
  obtain ⟨m, hm⟩ := hp_odd
  set k : ℕ := (p - 104955) / 2
  have hp_eq : p = 104955 + 2 * k := by omega
  have hk_lt : k < 43008 := by omega
  have hchk := List.all_eq_true.mp no_hits k (List.mem_range.mpr hk_lt)
  unfold checkP at hchk
  rw [← hp_eq] at hchk
  have hE_mem : E ∈ ([2, 14] : List ℕ) := by
    rcases hE_cases with h | h <;> simp [h]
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

end OMA.E470_104955

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird hprim
  rcases xs with _ | ⟨⟨p3, e3⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx0_1, hx0_2, hx0_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p5, e5⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx1_1, hx1_2, hx1_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p7, e7⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx2_1, hx2_2, hx2_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p23, e23⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx3_1, hx3_2, hx3_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p97, e97⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx4_1, hx4_2, hx4_eq⟩, hxs⟩
  rcases xs with _ | ⟨⟨p457, e457⟩, xs⟩
  · exact absurd hxs (by simp)
  rcases hxs with _ | ⟨⟨_, hx5_1, hx5_2, hx5_eq⟩, hxs⟩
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
    have hx1_e : e5 = 2 := (hx1_eq rfl).symm
    subst hx1_e
    subst hx2_1
    have hx2_e : e7 = 1 := (hx2_eq rfl).symm
    subst hx2_e
    subst hx3_1
    have hx3_e : e23 = 2 := (hx3_eq rfl).symm
    subst hx3_e
    subst hx4_1
    have hx4_e : e97 = 1 := (hx4_eq rfl).symm
    subst hx4_e
    subst hx5_1
    have hx5_e : e457 = 1 := (hx5_eq rfl).symm
    subst hx5_e
    rcases hys with ⟨hp_ge, _, hp_pr, hp_odd, ha_pos, hq_ge, _, hq_pr, _, hb_pos, _⟩
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pow_one, ← mul_assoc] at hbound hweird hprim
    exact OMA.E470_104955.close_case  hp_pr hp_odd hp_ge hq_pr hq_ge ha_pos hb_pos hbound hweird hprim
  · simp at hlen
