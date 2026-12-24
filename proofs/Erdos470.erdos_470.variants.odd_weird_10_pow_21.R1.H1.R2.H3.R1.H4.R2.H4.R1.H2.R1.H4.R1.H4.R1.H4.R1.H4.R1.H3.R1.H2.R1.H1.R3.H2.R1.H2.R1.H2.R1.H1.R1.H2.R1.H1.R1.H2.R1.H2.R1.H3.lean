import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.E470_C2_60259

open Finset ArithmeticFunction

private def A : ℕ := 34019808921
private def S : ℕ := 68038164480
private def D : ℕ := 1453362
private def U0 : ℕ := 122
private def U_A : ℕ := 34018355540

private def isSubsetSum (T : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ T, ∑ i ∈ s, i = x

private lemma isSubsetSum_mono {T₁ T₂ : Finset ℕ} (h : T₁ ⊆ T₂) {x : ℕ}
    (hx : isSubsetSum T₁ x) : isSubsetSum T₂ x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩

private lemma isSubsetSum_add_disj {T₁ T₂ : Finset ℕ} (hdisj : Disjoint T₁ T₂) {x y : ℕ}
    (hx : isSubsetSum T₁ x) (hy : isSubsetSum T₂ y) : isSubsetSum (T₁ ∪ T₂) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]

private lemma isSubsetSum_image_mul {T : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum T x) : isSubsetSum (T.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private lemma subsetMask_sound (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (subsetMask l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact isSubsetSum_mono (by simp) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hge, hbit⟩ := h2
      obtain ⟨s, hs, hsum⟩ := ih hnd.2 (x - d) hbit
      have hd_not : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro z hz
        rw [List.toFinset_cons]
        exact Finset.insert_subset_insert d hs hz
      · rw [Finset.sum_insert hd_not, hsum]
        omega

private def baseList : List ℕ := [1, 3, 7, 9, 19, 21, 23, 27, 31]

private def tailList : List ℕ := [
  43, 57, 63, 69, 81, 93, 103, 129, 133, 161,
  171, 189, 207, 217, 279, 301, 309, 387, 399, 437,
  483, 513, 567, 589, 621, 651, 713, 721, 817, 837,
  903, 927, 989, 1161, 1197, 1311, 1333, 1449, 1539, 1767,
  1863, 1953, 1957, 2139, 2163, 2369, 2451, 2511, 2709, 2781,
  2967, 3059, 3193, 3483, 3591, 3933, 3999, 4123, 4347, 4429,
  4991, 5301, 5719, 5859, 5871, 6417, 6489, 6923, 7107, 7353,
  8127, 8343, 8901, 9177, 9331, 9579, 10773, 11799, 11997, 12369,
  13041, 13287, 13547, 13699, 14973, 15903, 16583, 17157, 17577, 17613,
  18791, 19251, 19467, 20769, 21321, 22059, 22351, 24381, 25327, 26703,
  27531, 27993, 28737, 30659, 31003, 35397, 35991, 37107, 39861, 40641,
  41097, 44919, 45011, 47709, 49749, 51471, 52839, 56373, 57753, 58401,
  60667, 62307, 63963, 66177, 67053, 73439, 75981, 80109, 82593, 83979,
  84151, 86211, 91977, 93009, 94829, 101867, 107973, 111321, 119583, 121923,
  123291, 131537, 134757, 135033, 137299, 149247, 154413, 158517, 169119, 177289,
  182001, 186921, 191889, 201159, 214613, 220317, 227943, 247779, 251937, 252453,
  258633, 275931, 279027, 284487, 305601, 315077, 333963, 358749, 365769, 369873,
  394611, 404271, 405099, 411897, 424669, 447741, 463239, 507357, 514073, 531867,
  546003, 560763, 582521, 589057, 603477, 643839, 660951, 683829, 713069, 755811,
  757359, 827793, 837081, 853461, 916803, 945231, 961093, 1097307, 1109619, 1183833,
  1215297, 1235691, 1274007, 1343223, 1395341, 1522071, 1542219, 1595601, 1638009, 1747563,
  1767171, 1810431, 1931517, 1935473, 1982853, 2051487, 2139207, 2272077, 2483379, 2511243,
  2560383, 2608681, 2750409, 2835693, 2883279, 3157877, 3551499, 3645891, 3707073, 3822021,
  4077647, 4186023, 4626657, 4786803, 4914027, 5242689, 5301513, 5794551, 5806419, 5948559,
  6417621, 6816231, 7681149, 7826043, 8251227, 8507079, 8649837, 9473631, 9767387, 10654497,
  11121219, 11466063, 12232941, 12558069, 13548311, 13879971, 14360409, 15728067, 15904539, 17383653,
  17419257, 18260767, 19252863, 22105139, 23478129, 25521237, 25949511, 28420893, 29302161, 34398189,
  36698823, 37674207, 40644933, 41639913, 47184201, 47713617, 52257771, 54782301, 57758589, 59999663,
  66315417, 70434387, 77848533, 85262679, 87906483, 110096469, 113022621, 121934799, 156773313, 164346903,
  179998989, 198946251, 211303161, 255788037, 263719449, 330289407, 365804397, 419997641, 493040709, 539996967,
  596838753, 791158347, 1097413191, 1259992923, 1479122127, 1619990901, 1790516259, 3779978769, 4859972703, 11339936307
]

private theorem base_nodup : baseList.Nodup := by decide
private theorem base_dvd : baseList.all (fun d => A % d == 0) = true := by decide
private theorem base_cov_bool :
    (List.range' 19 (U0 - 19 + 1)).all (fun x => (subsetMask baseList).testBit x) = true := by
  decide

private lemma base_cov (x : ℕ) (h1 : 19 ≤ x) (h2 : x ≤ U0) :
    isSubsetSum baseList.toFinset x := by
  have hmem : x ∈ List.range' 19 (U0 - 19 + 1) := by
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
private theorem grow_ok : checkGrow 19 U0 tailList U_A = true := by decide +kernel

private lemma A_divisors_cov (x : ℕ) (h1 : 19 ≤ x) (h2 : x ≤ U_A) :
    isSubsetSum A.divisors x := by
  have hnd : tailList.Nodup := (List.nodup_append.mp full_nodup).2.1
  have hdisj : ∀ d ∈ tailList, d ∉ baseList.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp full_nodup).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov := checkGrow_sound 19 U0 tailList U_A baseList.toFinset (by decide) hnd hdisj base_cov grow_ok x h1 h2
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
  have hA : A = 3 ^ 4 * 7 * 19 * 23 * 31 * 43 * 103 := by decide
  rw [hA]
  repeat rw [isMultiplicative_sigma.map_mul_of_coprime (by decide)]
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  have hp7 : sigma 1 7 = 8 := by decide
  have hp19 : sigma 1 19 = 20 := by decide
  have hp23 : sigma 1 23 = 24 := by decide
  have hp31 : sigma 1 31 = 32 := by decide
  have hp43 : sigma 1 43 = 44 := by decide
  have hp103 : sigma 1 103 = 104 := by decide
  rw [hp7, hp19, hp23, hp31, hp43, hp103]
  decide

private lemma not_dvd_A_of_gt_103 {p : ℕ} (hp : p.Prime) (hgt : 103 < p) : ¬ p ∣ A := by
  intro hd
  have hA : A = 3 ^ 4 * 7 * 19 * 23 * 31 * 43 * 103 := by decide
  rw [hA] at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with (((((h3 | h7) | h19) | h23) | h31) | h43) | h103
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h3); omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h7; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp h19; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 23)).mp h23; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 31)).mp h31; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp h43; omega
  · have := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 103)).mp h103; omega

private lemma small_even_in_A (x : ℕ) (hx : x = 4 ∨ x = 8 ∨ x = 10 ∨ x = 12 ∨ x = 16) :
    isSubsetSum A.divisors x := by
  have hsub : baseList.toFinset ⊆ A.divisors := by
    intro d hd
    rw [Nat.mem_divisors]
    exact ⟨Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp (List.all_eq_true.mp base_dvd d (List.mem_toFinset.mp hd))),
      by decide⟩
  apply isSubsetSum_mono hsub
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact ⟨{1, 3}, by decide, by decide⟩
  · exact ⟨{1, 7}, by decide, by decide⟩
  · exact ⟨{1, 9}, by decide, by decide⟩
  · exact ⟨{3, 9}, by decide, by decide⟩
  · exact ⟨{7, 9}, by decide, by decide⟩

private def checkP (k : ℕ) : Bool :=
  let p := 60259 + 2 * k
  let denom := D * p - S
  [2, 6, 14, 18].all fun E =>
    let num := S * (p + 1) - E
    (num % denom != 0) ||
      let q := num / denom
      (q ≤ p) || (A * p * q ≥ 10 ^ 21)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem no_hits : (List.range 16686).all checkP = true := by decide +kernel

private lemma core (p a q b : ℕ)
    (hp : p.Prime) (hp_odd : Odd p) (hp_ge : 60259 ≤ p) (ha : 0 < a)
    (hq : q.Prime) (hq_ge : p + 2 ≤ q) (hb : 0 < b)
    (hbound : A * p ^ a * q ^ b < 10 ^ 21)
    (hweird : (A * p ^ a * q ^ b).Weird) : False := by
  have ha1 : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have h1 : 60259 ^ 2 ≤ p ^ a :=
      le_trans (Nat.pow_le_pow_left hp_ge 2) (Nat.pow_le_pow_right hp.pos ha2)
    have h2 : 60261 ≤ q ^ b :=
      le_trans (by omega) (Nat.le_self_pow (by omega) q)
    have h3 : A * 60259 ^ 2 * 60261 ≤ A * p ^ a * q ^ b := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left A h1) h2
    have h4 : 10 ^ 21 ≤ A * 60259 ^ 2 * 60261 := by decide
    omega
  have hb1 : b = 1 := by
    by_contra hne
    have hb2 : 2 ≤ b := by omega
    have h1 : 60259 ≤ p ^ a := le_trans hp_ge (Nat.le_self_pow (by omega) p)
    have h2 : 60261 ^ 2 ≤ q ^ b :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_right hq.pos hb2)
    have h3 : A * 60259 * 60261 ^ 2 ≤ A * p ^ a * q ^ b := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left A h1) h2
    have h4 : 10 ^ 21 ≤ A * 60259 * 60261 ^ 2 := by decide
    omega
  subst ha1; subst hb1
  simp only [pow_one] at hbound hweird
  set n : ℕ := A * p * q
  have hn_pos : 0 < n := by
    have : 0 < A := by decide
    exact Nat.mul_pos (Nat.mul_pos this hp.pos) hq.pos
  have hp_ndvd : ¬ p ∣ A := not_dvd_A_of_gt_103 hp (by omega)
  have hq_ndvd_A : ¬ q ∣ A := not_dvd_A_of_gt_103 hq (by omega)
  have hq_ndvd_p : ¬ q ∣ p := fun h => by have := Nat.le_of_dvd hp.pos h; omega
  have hq_ndvd_Ap : ¬ q ∣ A * p := fun h => (hq.dvd_mul.mp h).elim hq_ndvd_A hq_ndvd_p
  have hcop1 : Nat.Coprime A p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
  have hcop2 : Nat.Coprime (A * p) q := (hq.coprime_iff_not_dvd.mpr hq_ndvd_Ap).symm
  have hsig : ∑ d ∈ n.divisors, d = S * (p + 1) * (q + 1) := by
    rw [← sigma_one_apply]
    change sigma 1 (A * p * q) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop2,
      isMultiplicative_sigma.map_mul_of_coprime hcop1,
      sigma_A, sigma_one_prime hp, sigma_one_prime hq]
  have hab : 2 * n < ∑ d ∈ n.divisors, d := by
    have h1 := sum_properDivisors_add_self n hn_pos
    have h2 : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hsum_lt : ∑ d ∈ n.divisors, d < 3 * n := by
    rw [hsig]
    dsimp only [n]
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
    have : S < D * 60259 := by decide
    have hD_pos : 0 < D := by decide
    nlinarith
  have h_ident : (D * p - S) * q + E = S * (p + 1) := by
    have h1 : S * (p + 1) * (q + 1) = (S + D) * p * q + E := by
      rw [← hD_def]; dsimp only [n] at hE_eq; linarith
    zify [le_of_lt hdp_gt]
    zify at h1
    linarith
  have hp_le : p ≤ 93629 := by
    by_contra! hgt
    have h1 : (D * p - S) * (p + 2) ≤ (D * p - S) * q := Nat.mul_le_mul_left _ hq_ge
    have h2 : (D * p - S) * (p + 2) ≤ S * (p + 1) := by omega
    have h3 : D * p * (p + 2) ≤ S * (p + 1) + S * (p + 2) := by
      zify [le_of_lt hdp_gt] at h2
      zify
      linarith
    have hD_val : D = 1453362 := rfl
    have hS_val : S = 68038164480 := rfl
    rw [hD_val, hS_val] at h3
    nlinarith
  have hq_le : q ≤ 488000 := by
    by_contra! hgt
    have h1 : A * 60259 * 488001 ≤ A * p * q :=
      Nat.mul_le_mul (Nat.mul_le_mul_left A hp_ge) (by omega)
    have h2 : 10 ^ 21 ≤ A * 60259 * 488001 := by decide
    omega
  have hcov_Ap : ∀ x, 19 ≤ x → x ≤ U_A * (p + 1) → isSubsetSum (A * p).divisors x :=
    lift_prime (by decide) hp hp_ndvd (by decide) (by
      have hU : U_A = 34018355540 := rfl
      omega) A_divisors_cov
  have hcov_n : ∀ x, 19 ≤ x → x ≤ U_A * (p + 1) * (q + 1) → isSubsetSum n.divisors x :=
    lift_prime (Nat.mul_pos (by decide) hp.pos) hq hq_ndvd_Ap (by decide) (by
      have hU : U_A = 34018355540 := rfl
      nlinarith) hcov_Ap
  have hE_lt19 : E < 19 := by
    by_contra! hge
    have hE_le : E ≤ U_A * (p + 1) * (q + 1) := by
      have hU : U_A = 34018355540 := rfl
      have hS_val : S = 68038164480 := rfl
      nlinarith
    exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt (hcov_n E hge hE_le)
  have hA_sub_n : A.divisors ⊆ n.divisors := by
    intro d hd
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨dvd_trans hd.1 (by dsimp only [n]; exact dvd_mul_of_dvd_left (dvd_mul_right A p) q),
      Nat.ne_of_gt hn_pos⟩
  have hE_cases : E = 2 ∨ E = 6 ∨ E = 14 ∨ E = 18 := by
    rcases hE_even with ⟨t, ht⟩
    have ht_lt : t ≤ 9 := by omega
    have ht_pos : 1 ≤ t := by omega
    interval_cases t
    · exact Or.inl (by omega)
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inl (by omega))))
    · exact Or.inr (Or.inl (by omega))
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inr (Or.inl (by omega)))))
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inr (Or.inr (Or.inl (by omega))))))
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exfalso; exact not_weird_of_subsetSum_excess n hn_pos hweird hsum_lt
        (isSubsetSum_mono hA_sub_n (small_even_in_A E (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
  obtain ⟨m, hm⟩ := hp_odd
  set k : ℕ := (p - 60259) / 2
  have hp_eq : p = 60259 + 2 * k := by omega
  have hk_lt : k < 16686 := by omega
  have hchk := List.all_eq_true.mp no_hits k (List.mem_range.mpr hk_lt)
  unfold checkP at hchk
  rw [← hp_eq] at hchk
  have hE_mem : E ∈ ([2, 6, 14, 18] : List ℕ) := by
    rcases hE_cases with h | h | h | h <;> simp [h]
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
  · exact absurd hbound (not_lt.mpr hge)

end OMA.E470_C2_60259

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro xs ys ⟨hxs, hys, hlen⟩ _
  dsimp only
  intro hbound hweird _
  rcases xs with _ | ⟨x1, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx1p, _, hx1e⟩, hxs⟩
  rcases xs with _ | ⟨x2, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx2p, _, hx2e⟩, hxs⟩
  rcases xs with _ | ⟨x3, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx3p, _, hx3e⟩, hxs⟩
  rcases xs with _ | ⟨x4, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx4p, _, hx4e⟩, hxs⟩
  rcases xs with _ | ⟨x5, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx5p, _, hx5e⟩, hxs⟩
  rcases xs with _ | ⟨x6, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx6p, _, hx6e⟩, hxs⟩
  rcases xs with _ | ⟨x7, xs⟩; · cases hxs
  rcases List.forall₂_cons.mp hxs with ⟨⟨_, hx7p, _, hx7e⟩, hxs⟩
  rcases xs with _ | ⟨_, _⟩; swap; · cases hxs
  rcases ys with _ | ⟨y1, ys⟩; · simp at hlen
  rcases ys with _ | ⟨y2, ys⟩; · simp at hlen
  rcases ys with _ | ⟨_, _⟩; swap; · simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨hy1c, _, hy1p, hy1o, hy1e, hy2c, _, hy2p, _, hy2e, _⟩
  have h1e : x1.2 = 4 := (hx1e rfl).symm
  have h2e : x2.2 = 1 := (hx2e rfl).symm
  have h3e : x3.2 = 1 := (hx3e rfl).symm
  have h4e : x4.2 = 1 := (hx4e rfl).symm
  have h5e : x5.2 = 1 := (hx5e rfl).symm
  have h6e : x6.2 = 1 := (hx6e rfl).symm
  have h7e : x7.2 = 1 := (hx7e rfl).symm
  have hn_eq : (([x1, x2, x3, x4, x5, x6, x7] ++ [y1, y2]).map fun (p, e) => p ^ e).prod =
      OMA.E470_C2_60259.A * y1.1 ^ y1.2 * y2.1 ^ y2.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hx1p, ← hx2p, ← hx3p, ← hx4p, ← hx5p, ← hx6p, ← hx7p,
      h1e, h2e, h3e, h4e, h5e, h6e, h7e]
    change 3 ^ 4 * (7 ^ 1 * (19 ^ 1 * (23 ^ 1 * (31 ^ 1 * (43 ^ 1 * (103 ^ 1 * (y1.1 ^ y1.2 * y2.1 ^ y2.2))))))) =
      34019808921 * y1.1 ^ y1.2 * y2.1 ^ y2.2
    ring
  rw [hn_eq] at hbound hweird
  exact OMA.E470_C2_60259.core y1.1 y1.2 y2.1 y2.2 hy1p hy1o hy1c hy1e hy2p hy2c hy2e hbound hweird
