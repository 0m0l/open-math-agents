import OMAReductions.R_oeis_a133802_R1

namespace OMA.P_oeis_a133802_R1_H1

open OMA.S_oeis_a133802

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]
private def tinyPrimes : List ℕ := [2, 3, 5, 7, 11]

private def isPrimeSmall (v : ℕ) : Bool :=
  decide (2 ≤ v) && tinyPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma mem_tiny_prime {p : ℕ} (hp : p ∈ tinyPrimes) : p.Prime := by
  simp only [tinyPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrimeSmall_of_prime {d : ℕ} (hd : d.Prime) : isPrimeSmall d = true := by
  simp only [isPrimeSmall, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hd.two_le, fun p hp => ?_⟩
  by_cases hmod : d % p = 0
  · left
    rcases hd.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · have := (mem_tiny_prime hp).two_le; omega
    · exact hself
  · right; exact hmod

private def checkSmallPrimes : Bool :=
  (List.range 103).all fun d => !isPrimeSmall d || smallPrimes.contains d

set_option maxRecDepth 4000 in
private lemma checkSmallPrimes_eq : checkSmallPrimes = true := by rfl

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 102) : d ∈ smallPrimes := by
  have hchk := checkSmallPrimes_eq
  unfold checkSmallPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hf | hmem
  · rw [isPrimeSmall_of_prime hd] at hf; exact absurd hf (by decide)
  · exact hmem

private lemma mem_smallPrimes_prime {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma isPrimeB_iff {v : ℕ} (hv : v ≤ 10400) : isPrimeB v = true ↔ v.Prime := by
  constructor
  · intro h
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨hv2, hall⟩ := h
    by_contra hnp
    have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
    have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
      rw [heq] at hd_prime; exact hnp hd_prime)
    have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le : v.minFac ≤ 102 := by nlinarith
    have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
    rcases hall v.minFac hd_mem with heq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)
  · intro hp
    simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
    refine ⟨hp.two_le, fun q hq => ?_⟩
    by_cases hmod : v % q = 0
    · left
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
      · have := (mem_smallPrimes_prime hq).two_le; omega
      · exact hself
    · right; exact hmod

private def isCousinB (p : ℕ) : Bool :=
  isPrimeB p && (isPrimeB (p + 4) || (decide (4 < p) && isPrimeB (p - 4)))

private lemma isCousinB_iff {p : ℕ} (hp : p ≤ 10000) : isCousinB p = true ↔ IsCousinPrime p := by
  unfold isCousinB IsCousinPrime
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rw [isPrimeB_iff (by omega), isPrimeB_iff (by omega), isPrimeB_iff (by omega)]

private def checkNoCousinSum (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun p => !(isCousinB p && isCousinB (n - p))

private lemma no_sum_of_check {n : ℕ} (hn : n ≤ 10000) (h : checkNoCousinSum n = true) :
    ¬ ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  rintro ⟨p, q, hp, hq, heq⟩
  unfold checkNoCousinSum at h
  rw [List.all_eq_true] at h
  have h1 := h p (List.mem_range.mpr (by omega))
  have hqeq : n - p = q := by omega
  rw [hqeq] at h1
  have hcp : isCousinB p = true := (isCousinB_iff (by omega)).mpr hp
  have hcq : isCousinB q = true := (isCousinB_iff (by omega)).mpr hq
  rw [hcp, hcq] at h1
  exact absurd h1 (by decide)

set_option maxRecDepth 20000 in
private lemma exc_chk_2 : checkNoCousinSum 2 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_4 : checkNoCousinSum 4 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_8 : checkNoCousinSum 8 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_12 : checkNoCousinSum 12 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_68 : checkNoCousinSum 68 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_72 : checkNoCousinSum 72 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_76 : checkNoCousinSum 76 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_278 : checkNoCousinSum 278 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_282 : checkNoCousinSum 282 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_286 : checkNoCousinSum 286 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_638 : checkNoCousinSum 638 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_642 : checkNoCousinSum 642 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_644 : checkNoCousinSum 644 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_648 : checkNoCousinSum 648 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_652 : checkNoCousinSum 652 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_908 : checkNoCousinSum 908 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_912 : checkNoCousinSum 912 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_916 : checkNoCousinSum 916 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_1058 : checkNoCousinSum 1058 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_1062 : checkNoCousinSum 1062 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_1066 : checkNoCousinSum 1066 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_1328 : checkNoCousinSum 1328 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_1332 : checkNoCousinSum 1332 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_1336 : checkNoCousinSum 1336 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_1418 : checkNoCousinSum 1418 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_1422 : checkNoCousinSum 1422 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2114 : checkNoCousinSum 2114 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2118 : checkNoCousinSum 2118 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2122 : checkNoCousinSum 2122 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2294 : checkNoCousinSum 2294 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2298 : checkNoCousinSum 2298 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2302 : checkNoCousinSum 2302 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2528 : checkNoCousinSum 2528 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2532 : checkNoCousinSum 2532 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2536 : checkNoCousinSum 2536 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2948 : checkNoCousinSum 2948 = true := by rfl
set_option maxRecDepth 20000 in
private lemma exc_chk_2952 : checkNoCousinSum 2952 = true := by rfl

private lemma exc_spec {n : ℕ} (h : n ∈ ({2, 4, 8, 12, 68, 72, 76, 278, 282, 286, 638, 642, 644, 648, 652, 908, 912, 916, 1058, 1062, 1066, 1328, 1332, 1336, 1418, 1422, 2114, 2118, 2122, 2294, 2298, 2302, 2528, 2532, 2536, 2948, 2952} : Set ℕ)) :
    0 < n ∧ Even n ∧ ¬ ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_4⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_8⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_12⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_68⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_72⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_76⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_278⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_282⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_286⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_638⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_642⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_644⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_648⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_652⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_908⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_912⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_916⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_1058⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_1062⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_1066⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_1328⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_1332⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_1336⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_1418⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_1422⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2114⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2118⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2122⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2294⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2298⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2302⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2528⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2532⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2536⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2948⟩
  · exact ⟨by omega, by decide, no_sum_of_check (by omega) exc_chk_2952⟩

private def excList : List ℕ := [2, 4, 8, 12, 68, 72, 76, 278, 282, 286, 638, 642, 644, 648, 652, 908, 912, 916, 1058, 1062, 1066, 1328, 1332, 1336, 1418, 1422, 2114, 2118, 2122, 2294, 2298, 2302, 2528, 2532, 2536, 2948, 2952]

private def checkRange (lo : ℕ) (W : List ℕ) : Bool :=
  (List.range 200).all fun d =>
    let k := lo + d
    let n := 2 * k
    decide (k = 0) || decide (5000 < k) || excList.contains n ||
      let p := W.getD d 0
      decide (p ≤ n) && isCousinB p && isCousinB (n - p)

private def w0 : List ℕ := [3, 3, 3, 3, 3, 3, 3, 3, 3, 7, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 3, 19, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 3, 3, 3, 3, 3, 7, 13, 3, 13, 3, 17, 7, 13, 11, 13, 19, 3, 19, 3, 3, 7, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 11, 13, 19, 17, 19, 43, 23, 43, 79, 47, 79, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 97, 3, 97, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 127, 23, 127, 37, 131, 37, 37, 41, 37, 43, 41, 43, 3, 3, 3, 3, 3, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 79, 3, 79, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 37, 113, 37, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19]
set_option maxRecDepth 20000 in
private lemma chk0 : checkRange 0 w0 = true := by rfl
private def w200 : List ℕ := [3, 19, 3, 23, 7, 13, 11, 13, 19, 17, 19, 43, 23, 43, 79, 47, 79, 37, 83, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 3, 19, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 109, 3, 109, 3, 113, 7, 13, 3, 13, 3, 17, 7, 13, 11, 13, 19, 17, 19, 37, 23, 37, 43, 41, 43, 37, 47, 37, 43, 41, 43, 109, 47, 109, 67, 113, 67, 97, 71, 97, 67, 101, 67, 109, 71, 109, 79, 113, 79, 97, 83, 97, 103, 101, 103, 97, 107, 97, 103, 101, 103, 109, 107, 109, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 3, 23, 3, 3, 3, 3, 3, 3, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 277, 3, 277, 3, 281, 7, 13, 11, 13, 19, 17, 19, 349, 23, 349, 307, 353, 307, 37, 311, 37, 43, 41, 43, 79, 47, 79, 229, 83, 229, 277, 233, 277, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 3, 13, 3, 17, 7, 13, 11, 13, 19, 17, 19, 37, 23, 37]
set_option maxRecDepth 20000 in
private lemma chk200 : checkRange 200 w200 = true := by rfl
private def w400 : List ℕ := [43, 41, 43, 37, 47, 37, 43, 41, 43, 79, 47, 79, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 97, 3, 97, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 3, 19, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 3, 3, 3, 3, 3, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 79, 3, 79, 3, 83, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 109, 3, 109, 3, 113, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 229, 113, 229, 37, 233, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 103, 71, 103, 37, 107, 37, 43, 41, 43, 3, 47, 3, 97, 3, 97, 103, 101, 103, 67, 107, 67, 223, 71, 223, 79, 3, 79, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 37, 113, 37, 37, 41, 37, 43, 41, 43, 499, 47, 499, 379, 503, 379, 67, 383, 67, 67, 71, 67, 79, 71, 79, 79, 83, 79, 439, 83, 439, 97, 443, 97, 97, 101, 97, 103, 101]
set_option maxRecDepth 20000 in
private lemma chk400 : checkRange 400 w400 = true := by rfl
private def w600 : List ℕ := [103, 109, 107, 109, 349, 113, 349, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 277, 233, 277, 37, 281, 37, 43, 41, 43, 379, 47, 379, 499, 383, 499, 307, 503, 307, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 3, 19, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 3, 23, 3, 37, 3, 37, 37, 41, 37, 43, 41, 43, 499, 47, 499, 79, 503, 79, 67, 83, 67, 67, 71, 67, 79, 71, 79, 79, 83, 79, 109, 83, 109, 97, 113, 97, 97, 101, 97, 103, 101, 103, 109, 107, 109, 3, 113, 3, 127, 3, 127, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 11, 13, 19, 17, 19, 43, 23, 43, 739, 47, 739, 37, 3, 37, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 37, 71, 37, 37, 41, 37, 43, 41, 43, 109, 47, 109, 97, 113, 97, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 3, 13, 3, 17, 7, 13, 11, 13, 19]
set_option maxRecDepth 20000 in
private lemma chk600 : checkRange 600 w600 = true := by rfl
private def w800 : List ℕ := [3, 19, 3, 23, 7, 13, 3, 13, 3, 17, 7, 13, 11, 13, 19, 17, 19, 37, 23, 37, 43, 41, 43, 37, 47, 37, 43, 41, 43, 79, 47, 79, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 97, 3, 97, 3, 101, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 127, 113, 127, 37, 131, 37, 43, 41, 43, 79, 47, 79, 739, 83, 739, 307, 743, 307, 67, 311, 67, 103, 71, 103, 79, 107, 79, 229, 83, 229, 487, 3, 487, 3, 491, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 877, 233, 877, 37, 881, 37, 43, 41, 43, 223, 47, 223, 229, 227, 229, 277, 233, 277, 67, 281, 67, 163, 71, 163, 79, 167, 79, 379, 3, 379, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 349, 23, 349, 37, 353, 37, 37, 41, 37, 43, 41, 43, 229, 47, 229, 349, 233, 349, 67, 353, 67, 67, 71, 67, 79, 71, 79, 79, 83, 79, 349, 83, 349, 97, 353, 97, 97, 101, 97, 103, 101, 103, 109, 107, 109, 379, 113, 379, 127, 3, 127]
set_option maxRecDepth 20000 in
private lemma chk800 : checkRange 800 w800 = true := by rfl
private def w1000 : List ℕ := [3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 457, 23, 457, 37, 461, 37, 37, 41, 37, 43, 41, 43, 439, 47, 439, 457, 443, 457, 67, 461, 67, 67, 71, 67, 79, 71, 79, 79, 83, 79, 487, 3, 487, 3, 491, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 3, 113, 3, 37, 3, 37, 43, 41, 43, 349, 47, 349, 859, 3, 859, 3, 863, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 739, 83, 739, 37, 743, 37, 43, 41, 43, 103, 47, 103, 109, 107, 109, 769, 113, 769, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 97, 233, 97, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 127, 23, 127, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 3, 3, 3, 3, 3, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 457, 83, 457, 37, 461, 37, 43, 41, 43, 103, 47, 103, 79, 3, 79, 3, 83, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 109, 3, 109, 3, 113, 7, 13, 3, 13, 3, 17]
set_option maxRecDepth 20000 in
private lemma chk1000 : checkRange 1000 w1000 = true := by rfl
private def w1200 : List ℕ := [7, 13, 11, 13, 19, 17, 19, 37, 23, 37, 43, 41, 43, 37, 47, 37, 43, 41, 43, 439, 3, 439, 3, 443, 7, 13, 11, 13, 19, 17, 19, 193, 23, 193, 79, 197, 79, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 67, 113, 67, 37, 71, 37, 43, 41, 43, 229, 47, 229, 3, 233, 3, 97, 3, 97, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 127, 23, 127, 97, 131, 97, 37, 101, 37, 43, 41, 43, 349, 47, 349, 457, 353, 457, 127, 461, 127, 67, 131, 67, 223, 71, 223, 79, 3, 79, 3, 83, 7, 13, 11, 13, 19, 17, 19, 103, 23, 103, 109, 107, 109, 37, 113, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 3, 67, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 11, 13, 19, 17, 19, 43, 23, 43, 79, 47, 79, 37, 83, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 97, 71, 97, 37, 101, 37, 43, 41, 43, 109]
set_option maxRecDepth 20000 in
private lemma chk1200 : checkRange 1200 w1200 = true := by rfl
private def w1400 : List ℕ := [3, 109, 3, 113, 7, 13, 11, 13, 19, 17, 19, 163, 23, 163, 79, 167, 79, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 109, 3, 109, 3, 113, 7, 13, 11, 13, 19, 17, 19, 193, 23, 193, 229, 197, 229, 37, 233, 37, 43, 41, 43, 109, 47, 109, 79, 113, 79, 229, 83, 229, 67, 233, 67, 97, 71, 97, 79, 101, 79, 109, 83, 109, 3, 113, 3, 97, 3, 97, 3, 101, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 127, 233, 127, 37, 131, 37, 43, 41, 43, 313, 47, 313, 349, 317, 349, 307, 353, 307, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 11, 13, 19, 17, 19, 43, 23, 43, 379, 47, 379, 37, 383, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 277, 71, 277, 37, 281, 37, 43, 41, 43, 109, 47, 109, 97, 113, 97, 103, 101, 103, 67, 107, 67, 463, 71, 463, 79, 467, 79, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 109, 3, 109, 3, 113, 7]
set_option maxRecDepth 20000 in
private lemma chk1400 : checkRange 1400 w1400 = true := by rfl
private def w1600 : List ℕ := [13, 11, 13, 19, 17, 19, 193, 23, 193, 1609, 3, 1609, 3, 1613, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 229, 83, 229, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 739, 23, 739, 67, 743, 67, 37, 71, 37, 43, 41, 43, 223, 47, 223, 229, 227, 229, 97, 233, 97, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 349, 23, 349, 757, 353, 757, 37, 761, 37, 43, 41, 43, 229, 47, 229, 79, 233, 79, 967, 83, 967, 67, 971, 67, 97, 71, 97, 79, 101, 79, 109, 83, 109, 397, 113, 397, 97, 401, 97, 103, 101, 103, 109, 107, 109, 379, 3, 379, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 739, 23, 739, 37, 743, 37, 37, 41, 37, 43, 41, 43, 193, 47, 193, 439, 197, 439, 67, 443, 67, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 97, 23, 97, 97, 101, 97, 37, 101, 37, 43, 41, 43, 499, 47, 499, 127, 503, 127, 127, 131, 127, 67, 131]
set_option maxRecDepth 20000 in
private lemma chk1600 : checkRange 1600 w1600 = true := by rfl
private def w1800 : List ℕ := [67, 349, 71, 349, 79, 353, 79, 397, 3, 397, 3, 401, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 457, 113, 457, 37, 461, 37, 43, 41, 43, 499, 47, 499, 349, 503, 349, 457, 3, 457, 3, 461, 7, 13, 11, 13, 19, 17, 19, 379, 3, 379, 3, 383, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 1489, 113, 1489, 37, 1493, 37, 43, 41, 43, 1087, 47, 1087, 79, 1091, 79, 229, 83, 229, 67, 233, 67, 97, 71, 97, 79, 101, 79, 109, 83, 109, 769, 113, 769, 97, 3, 97, 3, 101, 7, 13, 11, 13, 19, 17, 19, 499, 23, 499, 127, 503, 127, 37, 131, 37, 43, 41, 43, 229, 47, 229, 769, 3, 769, 3, 773, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 349, 3, 349, 3, 353, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 379, 3, 379, 3, 383, 7, 13, 3, 13, 3, 17, 7, 13, 11, 13, 19, 17, 19, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 439, 23, 439, 67, 443, 67, 37, 71, 37, 43, 41, 43, 379, 47, 379, 79]
set_option maxRecDepth 20000 in
private lemma chk1800 : checkRange 1800 w1800 = true := by rfl
private def w2000 : List ℕ := [383, 79, 97, 3, 97, 3, 101, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 127, 113, 127, 37, 131, 37, 43, 41, 43, 109, 47, 109, 739, 113, 739, 877, 743, 877, 67, 881, 67, 229, 71, 229, 79, 233, 79, 769, 83, 769, 397, 773, 397, 97, 401, 97, 103, 101, 103, 109, 107, 109, 1429, 113, 1429, 277, 1433, 277, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 277, 3, 277, 3, 281, 7, 13, 11, 13, 19, 17, 19, 859, 23, 859, 277, 863, 277, 37, 281, 37, 43, 41, 43, 673, 47, 673, 79, 677, 79, 307, 83, 307, 67, 311, 67, 97, 71, 97, 79, 101, 79, 109, 83, 109, 397, 113, 397, 97, 401, 97, 103, 101, 103, 109, 107, 109, 349, 113, 349, 397, 353, 397, 127, 401, 127, 379, 131, 379, 163, 383, 163, 379, 167, 379, 397, 383, 397, 307, 401, 307, 163, 311, 163, 193, 167, 193, 1009, 197, 1009, 457, 1013, 457, 397, 461, 397, 193, 401, 193, 223, 197, 223, 229, 227, 229, 457, 233, 457, 463, 461, 463, 223, 467, 223, 229, 227, 229, 859, 233, 859, 487, 863, 487]
set_option maxRecDepth 20000 in
private lemma chk2000 : checkRange 2000 w2000 = true := by rfl
private def w2200 : List ℕ := [397, 491, 397, 277, 401, 277, 739, 281, 739, 499, 743, 499, 967, 503, 967, 277, 971, 277, 307, 281, 307, 313, 311, 313, 1429, 3, 1429, 3, 1433, 7, 13, 11, 13, 19, 17, 19, 859, 23, 859, 349, 863, 349, 37, 353, 37, 43, 41, 43, 823, 47, 823, 349, 827, 349, 379, 353, 379, 67, 3, 67, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 97, 23, 97, 37, 101, 37, 37, 41, 37, 43, 41, 43, 439, 47, 439, 127, 443, 127, 67, 131, 67, 67, 71, 67, 79, 71, 79, 79, 83, 79, 757, 83, 757, 97, 761, 97, 97, 101, 97, 103, 101, 103, 109, 107, 109, 757, 113, 757, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 757, 23, 757, 223, 761, 223, 37, 227, 37, 43, 41, 43, 769, 47, 769, 2347, 773, 2347, 757, 2351, 757, 67, 761, 67, 193, 71, 193, 79, 197, 79, 277, 83, 277, 823, 3, 823, 3, 827, 7, 13, 11, 13, 19, 17, 19, 307, 23, 307, 313, 311, 313, 37, 317, 37, 43, 41, 43, 859, 47, 859, 877, 3, 877, 3, 3, 7, 3, 11]
set_option maxRecDepth 20000 in
private lemma chk2200 : checkRange 2200 w2200 = true := by rfl
private def w2400 : List ℕ := [7, 13, 11, 13, 19, 17, 19, 907, 3, 907, 3, 911, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 397, 113, 397, 37, 401, 37, 43, 41, 43, 79, 47, 79, 79, 83, 79, 967, 83, 967, 67, 971, 67, 97, 71, 97, 79, 101, 79, 109, 83, 109, 457, 113, 457, 97, 461, 97, 103, 101, 103, 109, 107, 109, 1009, 113, 1009, 487, 3, 487, 3, 491, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 1087, 233, 1087, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 1087, 23, 1087, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 1567, 23, 1567, 97, 1571, 97, 37, 101, 37, 43, 41, 43, 79, 47, 79, 1597, 83, 1597, 127, 1601, 127, 67, 131, 67, 103, 71, 103, 79, 3, 79, 3, 83, 7, 13, 11, 13, 19, 17, 19, 103, 23, 103, 109, 107, 109, 37, 113, 37, 43, 41, 43, 127, 47, 127, 163, 131, 163, 349, 167, 349, 67, 353, 67, 1303, 71, 1303, 79, 1307, 79, 163, 83, 163, 379, 3, 379, 3, 383, 7, 13, 11, 13, 19, 17, 19, 193, 23, 193, 229]
set_option maxRecDepth 20000 in
private lemma chk2400 : checkRange 2400 w2400 = true := by rfl
private def w2600 : List ℕ := [197, 229, 37, 233, 37, 43, 41, 43, 487, 47, 487, 223, 491, 223, 229, 3, 229, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 739, 23, 739, 37, 743, 37, 37, 41, 37, 43, 41, 43, 313, 47, 313, 499, 317, 499, 67, 503, 67, 67, 71, 67, 79, 71, 79, 79, 83, 79, 349, 83, 349, 97, 353, 97, 97, 101, 97, 103, 101, 103, 109, 107, 109, 349, 3, 349, 3, 353, 7, 13, 11, 13, 19, 17, 19, 439, 23, 439, 379, 443, 379, 37, 383, 37, 43, 41, 43, 163, 47, 163, 613, 167, 613, 439, 617, 439, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 439, 3, 439, 3, 443, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 499, 233, 499, 37, 503, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 739, 3, 739, 3, 743, 7, 13, 11, 13, 19, 17, 19, 739, 23, 739, 79, 743, 79, 37, 83, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67]
set_option maxRecDepth 20000 in
private lemma chk2600 : checkRange 2600 w2600 = true := by rfl
private def w2800 : List ℕ := [97, 71, 97, 37, 101, 37, 43, 41, 43, 1489, 47, 1489, 97, 1493, 97, 103, 101, 103, 67, 107, 67, 163, 71, 163, 79, 3, 79, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 37, 113, 37, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 67, 71, 67, 37, 71, 37, 43, 41, 43, 739, 3, 739, 3, 743, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 79, 113, 79, 37, 83, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 163, 71, 163, 37, 167, 37, 43, 41, 43, 349, 47, 349, 97, 353, 97, 103, 3, 103, 3, 107, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 11, 13, 19, 17, 19, 43, 23, 43, 109, 47, 109, 37, 113, 37, 43, 41, 43, 67, 47, 67, 223, 71, 223, 79, 227, 79, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 97, 113, 97, 37, 101, 37, 43, 41, 43, 193, 47, 193, 499, 197, 499, 127, 503, 127, 67, 131, 67, 307, 71]
set_option maxRecDepth 20000 in
private lemma chk2800 : checkRange 2800 w2800 = true := by rfl
private def w3000 : List ℕ := [307, 79, 311, 79, 229, 3, 229, 3, 233, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 349, 113, 349, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 67, 233, 67, 37, 71, 37, 43, 41, 43, 313, 47, 313, 1579, 317, 1579, 97, 1583, 97, 67, 101, 67, 109, 71, 109, 79, 113, 79, 349, 83, 349, 127, 353, 127, 97, 131, 97, 103, 101, 103, 109, 107, 109, 379, 113, 379, 307, 383, 307, 127, 311, 127, 397, 131, 397, 613, 401, 613, 349, 617, 349, 457, 353, 457, 193, 3, 193, 3, 197, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 11, 13, 19, 17, 19, 43, 23, 43, 769, 47, 769, 37, 773, 37, 43, 41, 43, 67, 47, 67, 229, 71, 229, 79, 233, 79, 67, 83, 67, 643, 71, 643, 79, 647, 79, 103, 83, 103, 109, 107, 109, 97, 113, 97, 103, 101, 103, 109, 107, 109, 643, 113, 643, 499, 647, 499, 127, 503, 127, 307, 131, 307, 313, 311, 313, 163, 317, 163, 1579, 167, 1579, 937, 1583, 937, 163, 941, 163, 379, 167, 379, 193, 383, 193, 1429]
set_option maxRecDepth 20000 in
private lemma chk3000 : checkRange 3000 w3000 = true := by rfl
private def w3200 : List ℕ := [197, 1429, 397, 1433, 397, 193, 401, 193, 769, 197, 769, 223, 773, 223, 229, 227, 229, 907, 233, 907, 223, 911, 223, 229, 227, 229, 613, 233, 613, 769, 617, 769, 457, 773, 457, 463, 3, 463, 3, 467, 7, 13, 11, 13, 19, 17, 19, 277, 23, 277, 457, 281, 457, 37, 461, 37, 43, 41, 43, 739, 47, 739, 307, 743, 307, 313, 311, 313, 67, 317, 67, 499, 71, 499, 79, 3, 79, 3, 83, 7, 13, 11, 13, 19, 17, 19, 103, 23, 103, 109, 3, 109, 3, 113, 7, 13, 11, 13, 19, 17, 19, 823, 23, 823, 769, 827, 769, 37, 773, 37, 43, 41, 43, 79, 47, 79, 163, 83, 163, 439, 167, 439, 67, 443, 67, 103, 71, 103, 79, 107, 79, 193, 83, 193, 2539, 197, 2539, 97, 2543, 97, 103, 101, 103, 109, 107, 109, 223, 113, 223, 229, 227, 229, 127, 233, 127, 163, 131, 163, 499, 167, 499, 883, 503, 883, 1999, 887, 1999, 877, 3, 877, 3, 881, 7, 13, 11, 13, 19, 17, 19, 1279, 23, 1279, 757, 1283, 757, 37, 761, 37, 43, 41, 43, 313, 47, 313, 1009, 317, 1009, 937, 1013, 937]
set_option maxRecDepth 20000 in
private lemma chk3200 : checkRange 3200 w3200 = true := by rfl
private def w3400 : List ℕ := [67, 941, 67, 229, 71, 229, 79, 233, 79, 349, 83, 349, 277, 3, 277, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 277, 23, 277, 37, 281, 37, 37, 41, 37, 43, 41, 43, 2239, 47, 2239, 307, 2243, 307, 67, 311, 67, 67, 71, 67, 79, 71, 79, 79, 3, 79, 3, 83, 7, 13, 11, 13, 19, 17, 19, 103, 23, 103, 109, 107, 109, 37, 113, 37, 43, 41, 43, 127, 47, 127, 229, 131, 229, 499, 3, 499, 3, 503, 7, 13, 11, 13, 19, 17, 19, 163, 23, 163, 1429, 3, 1429, 3, 1433, 7, 13, 11, 13, 19, 17, 19, 193, 23, 193, 1549, 197, 1549, 37, 1553, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 103, 71, 103, 37, 107, 37, 43, 41, 43, 1609, 47, 1609, 97, 1613, 97, 103, 101, 103, 67, 107, 67, 379, 71, 379, 79, 383, 79, 127, 83, 127, 163, 131, 163, 97, 167, 97, 103, 101, 103, 109, 107, 109, 937, 113, 937, 163, 941, 163, 127, 167, 127, 349, 131, 349, 349, 353, 349, 277, 353, 277, 193, 281, 193, 229, 197]
set_option maxRecDepth 20000 in
private lemma chk3400 : checkRange 3400 w3400 = true := by rfl
private def w3600 : List ℕ := [229, 163, 233, 163, 379, 3, 379, 3, 383, 7, 13, 11, 13, 19, 17, 19, 193, 23, 193, 769, 197, 769, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 67, 233, 67, 37, 71, 37, 43, 41, 43, 463, 47, 463, 1609, 467, 1609, 97, 1613, 97, 67, 101, 67, 109, 71, 109, 79, 113, 79, 499, 83, 499, 127, 503, 127, 97, 131, 97, 103, 101, 103, 109, 107, 109, 1579, 113, 1579, 397, 1583, 397, 127, 401, 127, 379, 131, 379, 1693, 383, 1693, 349, 1697, 349, 397, 353, 397, 193, 401, 193, 163, 197, 163, 1213, 167, 1213, 379, 1217, 379, 457, 383, 457, 223, 461, 223, 193, 227, 193, 613, 197, 613, 1609, 617, 1609, 457, 1613, 457, 463, 461, 463, 223, 467, 223, 229, 227, 229, 439, 3, 439, 3, 443, 7, 13, 11, 13, 19, 17, 19, 463, 23, 463, 2539, 467, 2539, 37, 2543, 37, 43, 41, 43, 487, 47, 487, 1489, 491, 1489, 499, 3, 499, 3, 503, 7, 13, 11, 13, 19, 17, 19, 739, 23, 739, 739, 743, 739, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 769]
set_option maxRecDepth 20000 in
private lemma chk3600 : checkRange 3600 w3600 = true := by rfl
private def w3800 : List ℕ := [23, 769, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 1429, 23, 1429, 97, 1433, 97, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 127, 23, 127, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 3, 13, 3, 17, 7, 13, 11, 13, 19, 17, 19, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 97, 83, 97, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 17, 19, 127, 23, 127, 67, 131, 67, 37, 71, 37, 43, 41, 43, 1009, 47, 1009, 307, 1013, 307, 97, 311, 97, 67, 101, 67, 109, 71, 109, 79, 113, 79, 397, 3, 397, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 907, 23, 907, 37, 911, 37, 37, 41, 37, 43, 41, 43, 229, 47, 229, 397, 3, 397, 3, 401, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 277, 83, 277, 37, 281, 37, 43, 41, 43, 103, 47, 103, 109, 107, 109, 307, 113, 307]
set_option maxRecDepth 20000 in
private lemma chk3800 : checkRange 3800 w3800 = true := by rfl
private def w4000 : List ℕ := [67, 311, 67, 127, 71, 127, 79, 131, 79, 229, 83, 229, 487, 233, 487, 97, 491, 97, 103, 101, 103, 109, 107, 109, 349, 113, 349, 1087, 353, 1087, 127, 1091, 127, 193, 131, 193, 193, 197, 193, 379, 197, 379, 397, 383, 397, 487, 3, 487, 3, 491, 7, 13, 11, 13, 19, 17, 19, 907, 23, 907, 397, 911, 397, 37, 401, 37, 43, 41, 43, 349, 47, 349, 457, 353, 457, 277, 461, 277, 67, 281, 67, 229, 71, 229, 79, 3, 79, 3, 83, 7, 13, 11, 13, 19, 17, 19, 103, 23, 103, 109, 107, 109, 37, 113, 37, 43, 41, 43, 127, 47, 127, 349, 131, 349, 349, 353, 349, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 379, 23, 379, 97, 383, 97, 37, 3, 37, 3, 41, 7, 13, 11, 13, 19, 3, 19, 3, 3, 7, 3, 11, 7, 13, 11, 13, 19, 17, 19, 229, 23, 229, 37, 233, 37, 37, 41, 37, 43, 41, 43, 109, 47, 109, 79, 113, 79, 67, 83, 67, 67, 71, 67, 79, 71, 79, 79, 83, 79, 109, 83, 109, 97, 113, 97, 97, 101, 97, 103, 101]
set_option maxRecDepth 20000 in
private lemma chk4000 : checkRange 4000 w4000 = true := by rfl
private def w4200 : List ℕ := [103, 109, 107, 109, 739, 113, 739, 127, 743, 127, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 277, 3, 277, 3, 281, 7, 13, 11, 13, 19, 17, 19, 379, 23, 379, 307, 383, 307, 37, 311, 37, 43, 41, 43, 223, 47, 223, 79, 227, 79, 967, 83, 967, 67, 971, 67, 97, 71, 97, 79, 101, 79, 109, 83, 109, 1567, 113, 1567, 97, 3, 97, 3, 101, 7, 13, 11, 13, 19, 17, 19, 277, 23, 277, 127, 281, 127, 37, 131, 37, 43, 41, 43, 499, 47, 499, 307, 503, 307, 307, 311, 307, 67, 311, 67, 193, 71, 193, 79, 197, 79, 457, 3, 457, 3, 461, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 487, 113, 487, 37, 491, 37, 43, 41, 43, 229, 47, 229, 1009, 3, 1009, 3, 1013, 7, 13, 3, 13, 3, 17, 7, 13, 11, 13, 19, 17, 19, 37, 23, 37, 43, 41, 43, 37, 47, 37, 43, 41, 43, 859, 3, 859, 3, 863, 7, 13, 11, 13, 19, 17, 19, 223, 23, 223, 79, 227, 79, 37, 83, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19]
set_option maxRecDepth 20000 in
private lemma chk4200 : checkRange 4200 w4200 = true := by rfl
private def w4400 : List ℕ := [17, 19, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 739, 23, 739, 97, 743, 97, 37, 101, 37, 43, 41, 43, 163, 47, 163, 79, 167, 79, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 2347, 113, 2347, 37, 2351, 37, 43, 41, 43, 109, 47, 109, 229, 113, 229, 757, 233, 757, 67, 3, 67, 3, 71, 7, 13, 11, 13, 19, 17, 19, 277, 23, 277, 97, 281, 97, 37, 101, 37, 43, 41, 43, 439, 47, 439, 307, 443, 307, 127, 311, 127, 67, 131, 67, 223, 71, 223, 79, 3, 79, 3, 83, 7, 13, 11, 13, 19, 17, 19, 103, 23, 103, 109, 107, 109, 37, 113, 37, 43, 41, 43, 127, 47, 127, 439, 131, 439, 379, 443, 379, 67, 383, 67, 277, 71, 277, 79, 281, 79, 163, 83, 163, 1009, 167, 1009, 97, 1013, 97, 103, 101, 103, 109, 107, 109, 193, 113, 193, 349, 197, 349, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 229, 3, 229, 3, 233, 7, 13, 11, 13, 19, 17, 19, 379, 23, 379, 499, 383, 499, 37, 503, 37]
set_option maxRecDepth 20000 in
private lemma chk4400 : checkRange 4400 w4400 = true := by rfl
private def w4600 : List ℕ := [43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 97, 71, 97, 37, 101, 37, 43, 41, 43, 1549, 47, 1549, 97, 1553, 97, 103, 101, 103, 67, 107, 67, 853, 71, 853, 79, 3, 79, 3, 83, 7, 13, 11, 13, 19, 17, 19, 103, 23, 103, 109, 107, 109, 37, 113, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 3, 19, 3, 23, 7, 13, 11, 13, 19, 17, 19, 43, 23, 43, 439, 47, 439, 37, 443, 37, 43, 41, 43, 67, 47, 67, 193, 71, 193, 79, 197, 79, 67, 83, 67, 277, 71, 277, 79, 281, 79, 103, 83, 103, 109, 107, 109, 97, 3, 97, 3, 101, 7, 13, 11, 13, 19, 17, 19, 769, 23, 769, 127, 3, 127, 3, 131, 7, 13, 11, 13, 19, 17, 19, 1609, 23, 1609, 487, 1613, 487, 37, 491, 37, 43, 41, 43, 79, 47, 79, 739, 83, 739, 2617, 743, 2617, 67, 2621, 67, 103, 71, 103, 79, 107, 79, 229, 3, 229, 3, 233, 7, 13, 11, 13, 19, 17, 19, 109, 23, 109, 379, 113, 379, 37, 383, 37, 43, 41, 43, 163, 47]
set_option maxRecDepth 20000 in
private lemma chk4600 : checkRange 4600 w4600 = true := by rfl
private def w4800 : List ℕ := [163, 673, 167, 673, 3919, 677, 3919, 67, 3923, 67, 463, 3, 463, 3, 467, 7, 13, 11, 13, 19, 17, 19, 97, 23, 97, 103, 101, 103, 37, 107, 37, 43, 41, 43, 349, 47, 349, 127, 353, 127, 673, 131, 673, 67, 677, 67, 229, 71, 229, 79, 233, 79, 967, 83, 967, 163, 971, 163, 97, 167, 97, 103, 101, 103, 109, 107, 109, 397, 113, 397, 193, 3, 193, 3, 197, 7, 13, 11, 13, 19, 17, 19, 487, 23, 487, 223, 491, 223, 37, 227, 37, 43, 41, 43, 859, 3, 859, 3, 863, 7, 13, 11, 13, 19, 17, 19, 193, 23, 193, 79, 197, 79, 37, 83, 37, 43, 3, 43, 3, 47, 7, 13, 11, 13, 19, 17, 19, 67, 23, 67, 313, 71, 313, 37, 317, 37, 43, 41, 43, 1609, 47, 1609, 97, 3, 97, 3, 101, 7, 13, 11, 13, 19, 17, 19, 79, 23, 79, 127, 83, 127, 37, 131, 37, 43, 41, 43, 103, 47, 103, 109, 107, 109, 397, 113, 397, 67, 401, 67, 127, 71, 127, 79, 131, 79, 229, 83, 229, 967, 233, 967, 97, 971, 97, 103, 101, 103, 109, 107, 109, 379]
set_option maxRecDepth 20000 in
private lemma chk4800 : checkRange 4800 w4800 = true := by rfl
private def w5000 : List ℕ := [113, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]
set_option maxRecDepth 20000 in
private lemma chk5000 : checkRange 5000 w5000 = true := by rfl

private lemma solve_from_range {lo k : ℕ} {W : List ℕ}
    (hlo : lo ≤ k) (hhi : k < lo + 200) (hle : k ≤ 5000)
    (hnotexc : 2 * k ∉ excList) (hk0 : 0 < k)
    (hchk : checkRange lo W = true) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 2 * k = p + q := by
  unfold checkRange at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk (k - lo) (List.mem_range.mpr (by omega))
  have heq : lo + (k - lo) = k := by omega
  simp only [heq, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with ((h0 | hgt) | hexc) | hok
  · omega
  · omega
  · exact absurd hexc hnotexc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hple, hcp⟩, hcq⟩ := hok
    set p := W.getD (k - lo) 0
    exact ⟨p, 2 * k - p, (isCousinB_iff (by omega)).mp hcp, (isCousinB_iff (by omega)).mp hcq, by omega⟩

private lemma has_sum_of_even {k : ℕ} (hk0 : 0 < k) (hle : k ≤ 5000) (hnotexc : 2 * k ∉ excList) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ 2 * k = p + q := by
  by_cases h_2600 : k < 2600
  ·
    by_cases h_1200 : k < 1200
    ·
      by_cases h_600 : k < 600
      ·
        by_cases h_200 : k < 200
        ·
          exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk0
        ·
          by_cases h_400 : k < 400
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk200
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk400
      ·
        by_cases h_800 : k < 800
        ·
          exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk600
        ·
          by_cases h_1000 : k < 1000
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk800
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk1000
    ·
      by_cases h_1800 : k < 1800
      ·
        by_cases h_1400 : k < 1400
        ·
          exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk1200
        ·
          by_cases h_1600 : k < 1600
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk1400
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk1600
      ·
        by_cases h_2200 : k < 2200
        ·
          by_cases h_2000 : k < 2000
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk1800
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk2000
        ·
          by_cases h_2400 : k < 2400
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk2200
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk2400
  ·
    by_cases h_3800 : k < 3800
    ·
      by_cases h_3200 : k < 3200
      ·
        by_cases h_2800 : k < 2800
        ·
          exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk2600
        ·
          by_cases h_3000 : k < 3000
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk2800
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk3000
      ·
        by_cases h_3400 : k < 3400
        ·
          exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk3200
        ·
          by_cases h_3600 : k < 3600
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk3400
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk3600
    ·
      by_cases h_4400 : k < 4400
      ·
        by_cases h_4000 : k < 4000
        ·
          exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk3800
        ·
          by_cases h_4200 : k < 4200
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk4000
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk4200
      ·
        by_cases h_4800 : k < 4800
        ·
          by_cases h_4600 : k < 4600
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk4400
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk4600
        ·
          by_cases h_5000 : k < 5000
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk4800
          ·
            exact solve_from_range (by omega) (by omega) hle hnotexc hk0 chk5000

set_option maxHeartbeats 800000 in
private lemma solve_main : OMA.R_oeis_a133802_R1.H1 := by
  intro n hle
  constructor
  · rintro ⟨h0, ⟨k, rfl⟩, hnt⟩
    have h2k : k + k = 2 * k := by omega
    rw [h2k] at hnt ⊢
    by_contra hnot
    have hnotexc : 2 * k ∉ excList := by
      intro hmem
      apply hnot
      simp only [excList, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
      all_goals rw [h]; simp
    exact hnt (has_sum_of_even (by omega) (by omega) hnotexc)
  · exact exc_spec

end OMA.P_oeis_a133802_R1_H1

theorem OMA.solution : OMA.R_oeis_a133802_R1.H1 := OMA.P_oeis_a133802_R1_H1.solve_main
