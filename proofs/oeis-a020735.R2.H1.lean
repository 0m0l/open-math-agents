import OMAReductions.R_oeis_a020735_R2

namespace OMA.P_oeis_a020735_R2_H1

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

private def isPrimeB (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma isPrimeB_sound {v : ℕ} (hv : v ≤ 10400) (h : isPrimeB v = true) : v.Prime := by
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

private def checkRange (lo : ℕ) (W : List ℕ) : Bool :=
  (List.range 200).all fun d =>
    let k := lo + d
    let n := 2 * k + 1
    decide (n < 5) || decide (10004 < n) ||
      let m := W.getD d 0
      decide (m ^ 2 + m < n) && isPrimeB (n - (m ^ 2 + m))

private def w0 : List ℕ := [0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 0, 1, 0, 1, 4, 0, 1, 4, 2, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 4, 2, 3, 4, 3, 0, 1, 0, 1, 7, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 0, 1, 3, 0, 1, 0, 1, 4, 0, 1, 4, 0, 0, 1, 2, 2, 10, 0, 0, 1, 0, 0, 1, 2, 2, 7, 3, 0, 1, 6, 2, 4, 5, 0, 1, 0, 0, 1, 0, 1, 7, 0, 0, 1, 2, 2, 4, 0, 1, 7, 0, 1, 4, 0, 1, 7, 0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 2, 4, 0, 1, 4, 2, 4, 4, 3, 0, 1, 0, 0, 1, 0, 1, 10, 2, 3, 4, 3, 0, 1, 6, 0, 1, 5, 2, 13, 0, 0, 1, 0, 1, 4, 0, 1, 7, 2, 0, 1, 3, 0, 1, 5, 0, 1, 0, 1, 4, 0, 1, 4, 2, 0, 1]
set_option maxRecDepth 8000 in
private lemma chk0 : checkRange 0 w0 = true := by rfl
private def w200 : List ℕ := [0, 1, 7, 2, 0, 1, 3, 2, 4, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 0, 1, 0, 1, 10, 0, 1, 4, 2, 0, 1, 0, 0, 1, 0, 1, 16, 2, 3, 4, 0, 1, 4, 2, 0, 1, 0, 1, 7, 2, 0, 1, 0, 1, 4, 0, 1, 7, 2, 5, 4, 0, 0, 1, 2, 2, 10, 3, 3, 19, 5, 0, 1, 6, 0, 1, 5, 2, 7, 0, 1, 4, 0, 1, 4, 0, 0, 1, 2, 0, 1, 3, 2, 16, 0, 1, 4, 0, 1, 4, 0, 0, 1, 2, 0, 1, 3, 0, 1, 0, 0, 1, 2, 2, 4, 3, 0, 1, 6, 2, 4, 0, 0, 1, 0, 1, 4, 0, 1, 7, 0, 0, 1, 2, 2, 7, 3, 0, 1, 0, 1, 4, 0, 1, 7, 2, 0, 1, 3, 2, 7, 0, 1, 13, 2, 0, 1, 3, 2, 7, 0, 1, 10, 2, 0, 1, 3, 0, 1, 9, 0, 1, 0, 1, 4, 2, 0, 1, 3, 0, 1, 0, 1, 7, 2, 0, 1, 0, 1, 4, 2, 3, 7, 3, 0, 1, 5, 2, 7, 0, 1]
set_option maxRecDepth 8000 in
private lemma chk200 : checkRange 200 w200 = true := by rfl
private def w400 : List ℕ := [10, 2, 8, 4, 0, 0, 1, 2, 2, 10, 0, 0, 1, 0, 0, 1, 2, 2, 10, 0, 1, 4, 2, 4, 4, 3, 0, 1, 0, 0, 1, 0, 1, 7, 2, 3, 4, 3, 0, 1, 0, 0, 1, 0, 1, 13, 2, 3, 4, 3, 4, 4, 6, 0, 1, 0, 1, 7, 2, 0, 1, 3, 2, 4, 0, 1, 7, 2, 0, 1, 0, 1, 16, 0, 1, 13, 0, 1, 4, 2, 4, 7, 3, 0, 1, 0, 1, 7, 0, 1, 16, 0, 1, 4, 2, 0, 1, 3, 0, 1, 5, 2, 13, 5, 0, 1, 0, 1, 4, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 0, 1, 3, 2, 7, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 0, 1, 3, 2, 7, 5, 3, 4, 8, 0, 1, 0, 0, 1, 0, 1, 10, 0, 1, 4, 0, 1, 4, 2, 0, 1, 3, 0, 1, 5, 0, 1, 5, 2, 4, 5, 3, 4, 6, 5, 4, 0, 0, 1, 2, 2, 10, 0, 1, 19, 2, 0, 1, 3, 2, 7, 0, 1, 7, 0, 1, 4, 0, 1, 10, 2]
set_option maxRecDepth 8000 in
private lemma chk400 : checkRange 400 w400 = true := by rfl
private def w600 : List ℕ := [0, 1, 3, 2, 7, 5, 0, 1, 0, 1, 4, 0, 1, 7, 0, 0, 1, 2, 0, 1, 3, 2, 13, 5, 0, 1, 5, 2, 4, 0, 1, 10, 2, 5, 4, 3, 6, 13, 0, 0, 1, 0, 1, 7, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 1, 4, 2, 3, 4, 0, 0, 1, 2, 0, 1, 3, 2, 7, 5, 3, 4, 6, 6, 4, 5, 5, 7, 8, 5, 7, 0, 1, 16, 0, 1, 19, 0, 1, 7, 2, 0, 1, 3, 2, 10, 5, 3, 13, 5, 0, 1, 5, 2, 10, 0, 1, 10, 2, 7, 4, 3, 0, 1, 0, 0, 1, 0, 1, 7, 0, 1, 4, 2, 0, 1, 0, 0, 1, 2, 0, 1, 3, 2, 4, 5, 0, 1, 6, 2, 4, 0, 0, 1, 0, 0, 1, 0, 1, 19, 0, 1, 4, 2, 4, 4, 0, 1, 7, 2, 4, 16, 0, 1, 7, 2, 0, 1, 3, 2, 7, 5, 0, 1, 15, 0, 1, 0, 1, 10, 0, 1, 4, 2, 0, 1, 0, 1, 16, 2, 0, 1, 0, 1, 4, 2, 3, 10, 3, 0, 1]
set_option maxRecDepth 8000 in
private lemma chk600 : checkRange 600 w600 = true := by rfl
private def w800 : List ℕ := [0, 1, 7, 0, 0, 1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 3, 2, 7, 0, 1, 4, 2, 12, 4, 3, 5, 7, 6, 0, 1, 6, 0, 1, 0, 0, 1, 2, 2, 4, 3, 3, 4, 8, 4, 4, 8, 0, 1, 0, 0, 1, 2, 2, 10, 0, 1, 4, 2, 4, 4, 0, 0, 1, 2, 2, 10, 0, 1, 10, 2, 0, 1, 3, 0, 1, 5, 0, 1, 9, 0, 1, 5, 2, 4, 8, 3, 4, 6, 0, 1, 8, 0, 1, 0, 0, 1, 2, 2, 4, 3, 0, 1, 8, 2, 4, 0, 1, 7, 2, 5, 4, 0, 1, 19, 2, 0, 1, 3, 2, 7, 5, 3, 7, 0, 1, 4, 2, 8, 7, 3, 0, 1, 6, 0, 1, 0, 0, 1, 0, 0, 1, 2, 2, 4, 0, 1, 4, 2, 4, 4, 0, 1, 13, 0, 1, 10, 0, 1, 7, 2, 4, 7, 3, 4, 7, 0, 0, 1, 2, 2, 10, 3, 3, 19, 0, 0, 1, 2, 2, 13, 3, 3, 13, 9, 4, 4, 0, 1, 10, 0, 1, 10, 2, 0, 1, 3, 0, 1, 0, 0]
set_option maxRecDepth 8000 in
private lemma chk800 : checkRange 800 w800 = true := by rfl
private def w1000 : List ℕ := [1, 0, 1, 4, 2, 0, 1, 3, 0, 1, 6, 2, 16, 0, 0, 1, 2, 2, 4, 0, 1, 7, 2, 4, 4, 3, 0, 1, 5, 2, 10, 0, 1, 7, 0, 1, 4, 2, 9, 19, 0, 0, 1, 0, 0, 1, 2, 2, 10, 0, 1, 4, 2, 4, 4, 0, 0, 1, 2, 2, 10, 3, 3, 10, 0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 2, 4, 0, 1, 4, 2, 0, 1, 3, 2, 7, 5, 3, 13, 9, 0, 1, 5, 2, 7, 9, 3, 7, 6, 7, 4, 8, 0, 1, 0, 1, 13, 0, 1, 7, 2, 0, 1, 3, 2, 22, 9, 3, 7, 0, 0, 1, 0, 1, 10, 2, 0, 1, 3, 2, 4, 11, 3, 13, 0, 0, 1, 0, 1, 7, 2, 0, 1, 3, 0, 1, 14, 0, 1, 0, 1, 4, 2, 3, 4, 0, 0, 1, 2, 2, 13, 3, 3, 7, 5, 4, 4, 0, 1, 7, 0, 0, 1, 2, 0, 1, 0, 1, 16, 0, 1, 4, 2, 7, 4, 3, 0, 1, 6, 0, 1, 0, 0, 1, 2, 0, 1, 0, 1, 4, 0]
set_option maxRecDepth 8000 in
private lemma chk1000 : checkRange 1000 w1000 = true := by rfl
private def w1200 : List ℕ := [1, 4, 2, 5, 4, 0, 1, 16, 0, 1, 10, 0, 1, 7, 2, 4, 7, 3, 0, 1, 0, 1, 7, 0, 1, 10, 2, 7, 4, 0, 1, 13, 2, 0, 1, 3, 0, 1, 0, 1, 10, 2, 3, 4, 3, 10, 4, 8, 4, 10, 6, 0, 1, 5, 2, 16, 8, 3, 19, 6, 0, 1, 11, 2, 7, 0, 1, 22, 2, 0, 1, 0, 1, 10, 0, 0, 1, 2, 0, 1, 3, 2, 13, 9, 3, 4, 5, 8, 4, 0, 1, 10, 2, 5, 22, 0, 0, 1, 2, 2, 19, 3, 3, 7, 0, 1, 4, 2, 0, 1, 0, 1, 43, 2, 3, 10, 0, 1, 4, 2, 4, 16, 3, 0, 1, 5, 2, 13, 0, 0, 1, 0, 1, 4, 2, 0, 1, 3, 0, 1, 8, 0, 1, 0, 0, 1, 0, 1, 4, 0, 1, 4, 2, 0, 1, 0, 0, 1, 2, 0, 1, 3, 2, 4, 0, 0, 1, 2, 2, 4, 0, 1, 7, 2, 0, 1, 0, 1, 10, 2, 3, 7, 3, 0, 1, 5, 2, 7, 0, 1, 10, 2, 7, 4, 0, 0, 1, 2, 0, 1]
set_option maxRecDepth 8000 in
private lemma chk1200 : checkRange 1200 w1200 = true := by rfl
private def w1400 : List ℕ := [0, 0, 1, 2, 2, 4, 3, 3, 4, 0, 1, 4, 2, 5, 10, 3, 0, 1, 0, 1, 10, 0, 1, 7, 2, 0, 1, 3, 0, 1, 0, 1, 13, 2, 3, 4, 3, 6, 4, 0, 1, 19, 2, 0, 1, 3, 2, 13, 0, 1, 10, 0, 1, 4, 0, 1, 7, 2, 0, 1, 3, 2, 28, 0, 1, 13, 2, 7, 4, 0, 1, 7, 2, 4, 13, 3, 0, 1, 0, 1, 10, 0, 1, 10, 0, 0, 1, 2, 2, 13, 3, 3, 13, 5, 4, 4, 5, 6, 10, 0, 0, 1, 2, 2, 7, 0, 1, 13, 2, 0, 1, 0, 1, 7, 2, 3, 13, 3, 0, 1, 0, 1, 22, 2, 0, 1, 3, 2, 4, 9, 0, 1, 6, 0, 1, 5, 2, 7, 15, 0, 1, 0, 1, 4, 0, 1, 7, 2, 5, 4, 3, 4, 7, 14, 0, 1, 5, 2, 7, 0, 0, 1, 2, 2, 4, 3, 3, 7, 0, 1, 4, 2, 7, 10, 3, 5, 13, 8, 4, 10, 6, 0, 1, 0, 0, 1, 2, 2, 7, 3, 0, 1, 17, 0, 1, 0, 1, 22, 2, 3]
set_option maxRecDepth 8000 in
private lemma chk1400 : checkRange 1400 w1400 = true := by rfl
private def w1600 : List ℕ := [4, 0, 1, 4, 0, 1, 19, 2, 0, 1, 0, 1, 7, 2, 0, 1, 3, 2, 4, 5, 3, 7, 6, 5, 4, 0, 0, 1, 0, 0, 1, 2, 2, 19, 3, 0, 1, 8, 2, 4, 5, 3, 7, 5, 5, 4, 6, 6, 10, 0, 0, 1, 2, 0, 1, 3, 0, 1, 17, 0, 1, 0, 1, 4, 0, 0, 1, 2, 2, 4, 3, 0, 1, 0, 1, 4, 2, 3, 7, 0, 0, 1, 2, 2, 7, 0, 0, 1, 2, 2, 4, 3, 3, 7, 0, 0, 1, 2, 2, 7, 3, 3, 28, 0, 1, 4, 0, 1, 7, 2, 5, 10, 3, 4, 7, 6, 0, 1, 5, 2, 10, 5, 3, 7, 0, 1, 4, 2, 0, 1, 0, 0, 1, 0, 0, 1, 2, 2, 4, 3, 3, 4, 8, 4, 4, 0, 1, 13, 2, 0, 1, 3, 2, 22, 6, 0, 1, 12, 0, 1, 5, 2, 7, 0, 0, 1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 3, 2, 7, 0, 0, 1, 2, 2, 4, 3, 0, 1, 6, 2, 4, 0, 0, 1, 2, 2, 4, 0, 1, 7, 2]
set_option maxRecDepth 8000 in
private lemma chk1600 : checkRange 1600 w1600 = true := by rfl
private def w1800 : List ℕ := [4, 4, 3, 0, 1, 5, 0, 1, 0, 1, 10, 0, 1, 4, 2, 0, 1, 3, 0, 1, 18, 0, 1, 5, 2, 4, 5, 3, 4, 0, 1, 4, 2, 5, 7, 0, 0, 1, 0, 1, 10, 2, 3, 7, 3, 0, 1, 8, 0, 1, 0, 1, 16, 2, 0, 1, 3, 2, 4, 0, 1, 10, 2, 0, 1, 3, 0, 1, 12, 0, 1, 6, 2, 4, 5, 3, 4, 11, 5, 4, 0, 1, 7, 0, 0, 1, 2, 2, 22, 0, 1, 7, 2, 4, 4, 3, 0, 1, 0, 1, 10, 0, 1, 10, 2, 6, 4, 3, 4, 10, 0, 0, 1, 2, 2, 16, 0, 1, 10, 2, 4, 4, 3, 0, 1, 0, 0, 1, 2, 2, 28, 0, 1, 4, 2, 4, 4, 3, 0, 1, 0, 1, 16, 2, 0, 1, 3, 2, 4, 11, 3, 7, 6, 0, 1, 0, 1, 13, 0, 0, 1, 0, 1, 4, 0, 0, 1, 2, 2, 4, 3, 0, 1, 0, 1, 4, 2, 3, 10, 3, 5, 4, 6, 0, 1, 6, 2, 7, 5, 3, 16, 8, 6, 4, 0, 1, 19, 2, 5, 7]
set_option maxRecDepth 8000 in
private lemma chk1800 : checkRange 1800 w1800 = true := by rfl
private def w2000 : List ℕ := [0, 0, 1, 0, 1, 16, 0, 1, 10, 0, 0, 1, 2, 0, 1, 3, 2, 13, 5, 3, 4, 5, 6, 4, 0, 0, 1, 2, 0, 1, 3, 2, 16, 12, 3, 4, 0, 1, 4, 0, 1, 7, 2, 5, 13, 0, 0, 1, 2, 0, 1, 3, 2, 7, 5, 0, 1, 6, 2, 4, 5, 3, 13, 0, 0, 1, 0, 1, 10, 0, 1, 22, 2, 4, 4, 3, 0, 1, 0, 0, 1, 2, 2, 7, 3, 3, 4, 6, 0, 1, 6, 2, 7, 5, 3, 16, 18, 6, 4, 6, 0, 1, 8, 2, 7, 0, 1, 7, 0, 0, 1, 2, 2, 19, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 2, 4, 0, 1, 7, 0, 0, 1, 2, 2, 10, 0, 0, 1, 2, 2, 4, 0, 1, 7, 0, 1, 4, 2, 0, 1, 3, 2, 31, 9, 3, 10, 5, 6, 4, 5, 9, 16, 6, 0, 1, 6, 2, 13, 0, 0, 1, 2, 2, 4, 0, 1, 7, 2, 0, 1, 3, 0, 1, 5, 2, 10, 0, 1, 4, 2, 6, 4, 3, 5, 25, 0, 1, 7, 0, 1]
set_option maxRecDepth 8000 in
private lemma chk2000 : checkRange 2000 w2000 = true := by rfl
private def w2200 : List ℕ := [13, 2, 6, 10, 0, 1, 7, 2, 4, 7, 0, 0, 1, 2, 2, 16, 3, 3, 10, 5, 0, 1, 8, 0, 1, 0, 1, 13, 0, 1, 4, 0, 1, 4, 2, 4, 10, 3, 4, 7, 0, 0, 1, 2, 2, 16, 0, 1, 7, 2, 4, 4, 3, 0, 1, 5, 0, 1, 0, 0, 1, 0, 1, 4, 2, 3, 4, 3, 4, 4, 9, 4, 13, 0, 0, 1, 2, 2, 10, 3, 0, 1, 6, 0, 1, 9, 2, 7, 5, 3, 4, 0, 1, 4, 2, 0, 1, 3, 0, 1, 14, 0, 1, 9, 2, 4, 5, 3, 4, 8, 0, 1, 6, 2, 10, 14, 3, 16, 0, 0, 1, 0, 1, 7, 0, 0, 1, 2, 0, 1, 3, 0, 1, 5, 2, 4, 0, 1, 4, 0, 1, 4, 2, 5, 13, 0, 1, 7, 2, 4, 10, 0, 1, 7, 2, 4, 7, 3, 12, 7, 0, 0, 1, 2, 0, 1, 0, 1, 19, 2, 3, 4, 3, 7, 4, 0, 1, 16, 2, 0, 1, 3, 2, 10, 9, 3, 10, 6, 7, 4, 5, 0, 1, 0, 0, 1, 0, 1, 34, 0]
set_option maxRecDepth 8000 in
private lemma chk2200 : checkRange 2200 w2200 = true := by rfl
private def w2400 : List ℕ := [0, 1, 2, 2, 4, 3, 0, 1, 0, 1, 4, 2, 3, 19, 3, 0, 1, 6, 2, 7, 6, 3, 7, 5, 7, 4, 11, 6, 7, 6, 0, 1, 8, 2, 7, 0, 1, 16, 0, 1, 4, 2, 8, 7, 0, 1, 10, 2, 4, 10, 3, 0, 1, 5, 0, 1, 6, 2, 7, 0, 1, 4, 2, 7, 4, 0, 0, 1, 0, 1, 10, 0, 1, 19, 2, 0, 1, 3, 0, 1, 5, 2, 7, 0, 0, 1, 0, 1, 4, 2, 3, 13, 3, 0, 1, 8, 0, 1, 5, 0, 1, 0, 1, 4, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 2, 4, 3, 3, 19, 0, 1, 4, 2, 9, 7, 0, 1, 7, 2, 0, 1, 3, 2, 7, 5, 3, 16, 8, 0, 1, 0, 1, 13, 0, 1, 13, 2, 7, 4, 0, 0, 1, 2, 0, 1, 3, 0, 1, 5, 0, 1, 6, 2, 4, 5, 3, 4, 11, 5, 4, 6, 5, 22, 0, 1, 13, 0, 1, 7, 2, 6, 7, 3, 0, 1, 0, 1, 7, 2, 0, 1, 3, 2, 4, 0, 1, 13, 2, 0, 1]
set_option maxRecDepth 8000 in
private lemma chk2400 : checkRange 2400 w2400 = true := by rfl
private def w2600 : List ℕ := [3, 2, 13, 12, 0, 1, 6, 2, 4, 5, 3, 7, 8, 0, 1, 0, 0, 1, 0, 1, 13, 2, 3, 4, 3, 4, 4, 12, 4, 13, 0, 1, 7, 2, 6, 16, 0, 1, 10, 0, 0, 1, 2, 2, 7, 3, 3, 13, 0, 1, 4, 0, 1, 10, 0, 1, 19, 2, 4, 10, 3, 0, 1, 5, 2, 16, 0, 1, 7, 2, 10, 4, 3, 0, 1, 0, 1, 31, 2, 3, 13, 3, 6, 4, 8, 4, 16, 6, 5, 7, 0, 1, 16, 0, 1, 10, 0, 1, 64, 0, 1, 7, 2, 0, 1, 3, 0, 1, 0, 0, 1, 2, 2, 4, 3, 0, 1, 6, 0, 1, 0, 0, 1, 2, 0, 1, 3, 2, 4, 6, 3, 4, 8, 5, 4, 0, 1, 7, 0, 0, 1, 0, 1, 7, 2, 3, 7, 3, 4, 4, 0, 0, 1, 0, 1, 25, 2, 3, 10, 0, 0, 1, 2, 0, 1, 0, 1, 7, 2, 3, 4, 3, 6, 4, 5, 4, 10, 8, 0, 1, 5, 0, 1, 9, 0, 1, 0, 1, 4, 2, 0, 1, 3, 2, 4, 0, 1, 13, 2, 5]
set_option maxRecDepth 8000 in
private lemma chk2600 : checkRange 2600 w2600 = true := by rfl
private def w2800 : List ℕ := [4, 3, 6, 19, 9, 4, 7, 6, 9, 7, 5, 0, 1, 12, 2, 10, 6, 3, 7, 0, 0, 1, 2, 0, 1, 0, 0, 1, 0, 0, 1, 2, 2, 4, 0, 1, 4, 2, 4, 4, 3, 0, 1, 5, 0, 1, 0, 1, 7, 2, 0, 1, 3, 2, 4, 0, 1, 7, 0, 1, 4, 2, 6, 19, 3, 4, 10, 6, 0, 1, 0, 0, 1, 2, 0, 1, 3, 2, 4, 6, 3, 4, 8, 5, 4, 5, 5, 16, 17, 0, 1, 0, 1, 19, 2, 0, 1, 3, 2, 4, 0, 1, 7, 0, 1, 4, 0, 1, 19, 2, 0, 1, 3, 0, 1, 5, 2, 7, 5, 0, 1, 0, 1, 4, 0, 0, 1, 2, 0, 1, 0, 1, 13, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 2, 4, 3, 3, 7, 0, 1, 4, 0, 1, 7, 2, 5, 7, 3, 4, 13, 6, 0, 1, 0, 1, 10, 2, 3, 7, 0, 1, 4, 2, 4, 10, 3, 0, 1, 5, 2, 10, 12, 3, 10, 5, 9, 4, 8, 10, 7, 0, 1, 22, 0, 1, 10, 2, 6, 25, 3]
set_option maxRecDepth 8000 in
private lemma chk2800 : checkRange 2800 w2800 = true := by rfl
private def w3000 : List ℕ := [4, 13, 12, 0, 1, 0, 1, 16, 2, 3, 13, 3, 8, 4, 0, 1, 10, 2, 0, 1, 3, 0, 1, 0, 1, 13, 0, 1, 4, 2, 13, 4, 3, 0, 1, 6, 0, 1, 5, 0, 1, 5, 2, 4, 0, 0, 1, 2, 2, 4, 0, 1, 13, 2, 4, 4, 0, 1, 10, 2, 0, 1, 3, 2, 7, 0, 0, 1, 2, 2, 4, 0, 1, 7, 2, 0, 1, 3, 2, 19, 5, 0, 1, 12, 2, 4, 0, 1, 7, 2, 5, 4, 3, 7, 7, 9, 4, 16, 0, 0, 1, 0, 1, 7, 2, 0, 1, 3, 0, 1, 0, 1, 13, 2, 0, 1, 3, 2, 4, 6, 3, 10, 6, 0, 1, 5, 2, 7, 0, 1, 10, 0, 1, 4, 0, 0, 1, 2, 0, 1, 3, 2, 7, 0, 1, 4, 2, 11, 4, 0, 0, 1, 2, 2, 10, 0, 1, 13, 0, 1, 4, 0, 1, 7, 0, 1, 7, 2, 0, 1, 3, 0, 1, 5, 2, 16, 0, 1, 4, 0, 0, 1, 2, 0, 1, 3, 0, 1, 9, 0, 1, 5, 2, 4, 0, 1, 4, 2, 0, 1]
set_option maxRecDepth 8000 in
private lemma chk3000 : checkRange 3000 w3000 = true := by rfl
private def w3200 : List ℕ := [3, 2, 16, 9, 3, 10, 9, 6, 4, 5, 0, 1, 8, 0, 1, 6, 2, 7, 15, 3, 4, 9, 7, 4, 0, 0, 1, 2, 2, 13, 3, 3, 28, 12, 0, 1, 0, 1, 7, 2, 0, 1, 3, 2, 4, 0, 1, 28, 2, 5, 4, 3, 7, 7, 12, 4, 19, 6, 9, 13, 0, 1, 7, 2, 0, 1, 3, 2, 7, 9, 3, 13, 8, 0, 1, 0, 0, 1, 2, 2, 10, 0, 1, 4, 0, 0, 1, 2, 0, 1, 0, 1, 7, 2, 3, 4, 3, 6, 4, 0, 1, 7, 2, 0, 1, 3, 2, 16, 17, 0, 1, 6, 2, 4, 5, 3, 7, 8, 0, 1, 6, 2, 16, 12, 3, 13, 0, 1, 4, 0, 0, 1, 2, 2, 16, 3, 0, 1, 12, 0, 1, 5, 2, 10, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 0, 1, 3, 2, 7, 0, 1, 4, 2, 9, 4, 3, 0, 1, 0, 1, 16, 2, 3, 7, 3, 6, 4, 12, 4, 7, 0, 0, 1, 2, 2, 10, 3, 3, 19, 0, 0, 1, 2, 2, 7, 0, 0, 1, 2, 2]
set_option maxRecDepth 8000 in
private lemma chk3200 : checkRange 3200 w3200 = true := by rfl
private def w3400 : List ℕ := [4, 0, 1, 19, 2, 4, 4, 3, 7, 7, 5, 0, 1, 0, 0, 1, 0, 1, 7, 2, 0, 1, 3, 2, 4, 8, 3, 13, 0, 1, 4, 0, 1, 22, 0, 0, 1, 2, 2, 7, 3, 0, 1, 5, 2, 4, 5, 3, 7, 0, 1, 4, 2, 0, 1, 0, 1, 13, 0, 1, 25, 2, 6, 4, 3, 4, 10, 8, 4, 7, 5, 8, 13, 0, 0, 1, 2, 2, 19, 0, 0, 1, 2, 0, 1, 0, 1, 13, 0, 1, 4, 0, 1, 4, 2, 0, 1, 3, 0, 1, 0, 1, 7, 2, 3, 4, 0, 1, 4, 0, 1, 7, 2, 0, 1, 3, 2, 16, 9, 0, 1, 0, 1, 4, 2, 3, 7, 3, 0, 1, 6, 2, 13, 9, 0, 1, 5, 2, 4, 0, 1, 7, 2, 5, 4, 3, 10, 7, 15, 4, 10, 0, 1, 10, 0, 1, 7, 2, 9, 25, 0, 1, 7, 0, 0, 1, 2, 2, 10, 3, 3, 13, 6, 4, 4, 0, 1, 16, 2, 0, 1, 3, 2, 10, 6, 3, 13, 8, 0, 1, 5, 2, 7, 0, 1, 28, 0, 1, 4, 2]
set_option maxRecDepth 8000 in
private lemma chk3400 : checkRange 3400 w3400 = true := by rfl
private def w3600 : List ℕ := [6, 19, 3, 0, 1, 0, 0, 1, 2, 0, 1, 3, 2, 4, 0, 1, 4, 2, 0, 1, 3, 0, 1, 0, 1, 13, 0, 1, 4, 2, 6, 4, 3, 4, 7, 6, 4, 7, 5, 6, 28, 0, 1, 10, 2, 8, 7, 3, 0, 1, 8, 2, 43, 0, 0, 1, 2, 2, 4, 3, 0, 1, 6, 2, 4, 0, 0, 1, 2, 2, 4, 3, 3, 10, 0, 0, 1, 2, 2, 13, 3, 3, 7, 12, 0, 1, 6, 2, 7, 5, 3, 25, 11, 7, 4, 6, 0, 1, 9, 2, 13, 8, 3, 7, 12, 0, 1, 11, 0, 1, 8, 2, 7, 15, 3, 4, 0, 1, 4, 2, 5, 10, 3, 5, 7, 0, 1, 22, 0, 0, 1, 2, 2, 7, 3, 3, 7, 6, 0, 1, 0, 1, 16, 0, 0, 1, 2, 2, 4, 0, 1, 10, 2, 0, 1, 3, 2, 7, 0, 1, 10, 0, 1, 4, 0, 1, 7, 2, 0, 1, 0, 1, 7, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 2, 4, 3, 0, 1, 0, 1, 4, 0, 1, 10, 0, 0, 1, 2, 2, 10]
set_option maxRecDepth 8000 in
private lemma chk3600 : checkRange 3600 w3600 = true := by rfl
private def w3800 : List ℕ := [3, 0, 1, 0, 1, 4, 2, 3, 7, 3, 0, 1, 6, 2, 7, 6, 3, 22, 5, 0, 1, 0, 1, 7, 0, 1, 28, 2, 10, 4, 3, 4, 16, 9, 0, 1, 0, 1, 7, 2, 0, 1, 3, 0, 1, 0, 1, 7, 2, 0, 1, 0, 1, 4, 2, 3, 10, 3, 0, 1, 5, 0, 1, 0, 1, 10, 2, 3, 4, 3, 0, 1, 6, 2, 10, 14, 0, 1, 0, 0, 1, 2, 2, 34, 3, 3, 4, 8, 4, 4, 9, 5, 13, 5, 0, 1, 0, 1, 7, 2, 3, 13, 3, 9, 4, 21, 4, 7, 0, 1, 13, 0, 1, 10, 0, 1, 10, 2, 4, 19, 0, 1, 7, 2, 4, 10, 0, 1, 19, 2, 4, 10, 3, 0, 1, 5, 0, 1, 0, 0, 1, 0, 1, 4, 2, 3, 4, 3, 4, 4, 0, 1, 13, 0, 1, 16, 2, 6, 19, 0, 1, 7, 2, 0, 1, 3, 0, 1, 0, 1, 13, 2, 3, 4, 0, 0, 1, 2, 2, 16, 3, 0, 1, 5, 2, 4, 8, 3, 10, 5, 5, 4, 11, 10, 7, 6, 0, 1, 9, 2]
set_option maxRecDepth 8000 in
private lemma chk3800 : checkRange 3800 w3800 = true := by rfl
private def w4000 : List ℕ := [19, 14, 3, 7, 0, 0, 1, 2, 0, 1, 3, 2, 16, 9, 3, 4, 11, 6, 4, 0, 1, 10, 2, 5, 7, 3, 0, 1, 12, 0, 1, 12, 2, 7, 0, 1, 4, 2, 14, 4, 0, 1, 37, 0, 0, 1, 0, 1, 19, 2, 0, 1, 3, 2, 4, 0, 1, 7, 0, 1, 4, 0, 1, 10, 2, 4, 13, 3, 4, 16, 5, 4, 7, 0, 1, 16, 2, 16, 7, 3, 0, 1, 6, 0, 1, 0, 1, 13, 2, 0, 1, 3, 2, 4, 6, 0, 1, 8, 2, 4, 5, 3, 16, 9, 0, 1, 6, 2, 7, 0, 0, 1, 2, 2, 4, 0, 0, 1, 0, 1, 4, 0, 1, 7, 2, 4, 4, 3, 4, 19, 5, 0, 1, 5, 0, 1, 0, 1, 7, 2, 3, 4, 3, 0, 1, 0, 0, 1, 0, 1, 10, 2, 3, 4, 3, 0, 1, 6, 0, 1, 5, 2, 7, 5, 0, 1, 6, 2, 4, 6, 3, 7, 8, 5, 4, 11, 0, 1, 14, 2, 13, 0, 1, 7, 0, 1, 4, 2, 0, 1, 3, 2, 7, 0, 0, 1, 2, 2, 4, 3]
set_option maxRecDepth 8000 in
private lemma chk4000 : checkRange 4000 w4000 = true := by rfl
private def w4200 : List ℕ := [3, 10, 6, 4, 4, 6, 13, 13, 5, 0, 1, 0, 1, 10, 0, 0, 1, 2, 2, 4, 3, 0, 1, 0, 1, 4, 2, 3, 22, 3, 0, 1, 6, 0, 1, 6, 2, 7, 5, 3, 4, 14, 6, 4, 6, 5, 13, 8, 5, 7, 0, 1, 16, 2, 6, 13, 0, 1, 7, 2, 0, 1, 3, 0, 1, 5, 2, 13, 0, 0, 1, 0, 1, 4, 2, 3, 10, 3, 4, 4, 11, 0, 1, 5, 2, 10, 0, 1, 7, 2, 0, 1, 3, 2, 16, 9, 3, 7, 0, 0, 1, 2, 2, 22, 0, 1, 13, 2, 4, 4, 3, 0, 1, 0, 0, 1, 2, 2, 7, 3, 0, 1, 8, 0, 1, 6, 2, 7, 5, 3, 4, 0, 1, 4, 0, 1, 10, 2, 0, 1, 0, 1, 7, 2, 0, 1, 0, 1, 4, 0, 1, 7, 2, 0, 1, 3, 0, 1, 9, 0, 1, 5, 2, 4, 5, 0, 1, 6, 0, 1, 0, 1, 7, 0, 1, 4, 0, 1, 4, 2, 0, 1, 3, 2, 7, 5, 3, 7, 5, 0, 1, 0, 1, 7, 2, 3, 7, 3, 7, 4]
set_option maxRecDepth 8000 in
private lemma chk4200 : checkRange 4200 w4200 = true := by rfl
private def w4400 : List ℕ := [11, 0, 1, 0, 1, 13, 2, 3, 7, 0, 0, 1, 2, 2, 10, 0, 1, 7, 0, 0, 1, 2, 2, 10, 0, 1, 16, 2, 4, 4, 0, 0, 1, 0, 1, 10, 2, 3, 7, 3, 4, 4, 11, 0, 1, 5, 0, 1, 5, 2, 13, 6, 3, 4, 6, 8, 4, 11, 5, 7, 8, 0, 1, 9, 0, 1, 0, 1, 22, 2, 0, 1, 3, 2, 4, 0, 1, 31, 2, 5, 4, 0, 1, 22, 0, 0, 1, 2, 2, 7, 3, 3, 7, 12, 4, 4, 5, 8, 7, 0, 0, 1, 2, 0, 1, 0, 0, 1, 2, 2, 4, 3, 3, 4, 0, 1, 4, 2, 5, 10, 0, 0, 1, 2, 0, 1, 3, 2, 7, 0, 1, 4, 2, 0, 1, 3, 2, 13, 14, 3, 10, 6, 6, 4, 5, 0, 1, 11, 2, 7, 6, 0, 1, 12, 0, 1, 8, 2, 10, 9, 3, 4, 12, 0, 1, 8, 0, 1, 0, 1, 19, 2, 3, 4, 3, 0, 1, 12, 0, 1, 0, 1, 7, 2, 3, 4, 0, 1, 4, 2, 0, 1, 3, 0, 1, 5, 2, 13, 12, 0]
set_option maxRecDepth 8000 in
private lemma chk4400 : checkRange 4400 w4400 = true := by rfl
private def w4600 : List ℕ := [1, 0, 1, 4, 0, 1, 7, 2, 5, 4, 0, 1, 13, 0, 1, 13, 2, 11, 7, 0, 0, 1, 2, 2, 13, 3, 3, 7, 0, 1, 4, 2, 7, 10, 3, 5, 13, 8, 0, 1, 0, 0, 1, 2, 2, 10, 0, 1, 4, 2, 4, 4, 3, 5, 10, 0, 1, 13, 2, 0, 1, 0, 1, 22, 2, 3, 7, 3, 0, 1, 0, 0, 1, 2, 0, 1, 3, 2, 4, 11, 3, 4, 6, 5, 4, 0, 1, 7, 0, 1, 13, 2, 6, 10, 3, 0, 1, 8, 0, 1, 5, 0, 1, 5, 2, 4, 0, 1, 4, 0, 0, 1, 2, 2, 10, 0, 0, 1, 0, 0, 1, 2, 2, 7, 3, 3, 4, 6, 4, 4, 0, 0, 1, 0, 1, 16, 0, 1, 7, 0, 1, 4, 2, 4, 7, 0, 1, 7, 0, 1, 10, 2, 6, 10, 3, 0, 1, 6, 2, 7, 0, 1, 13, 2, 7, 4, 0, 1, 19, 0, 1, 10, 2, 0, 1, 0, 1, 16, 2, 3, 19, 3, 11, 4, 5, 4, 10, 6, 5, 13, 5, 8, 13, 0, 1, 16, 2, 7, 22, 3]
set_option maxRecDepth 8000 in
private lemma chk4600 : checkRange 4600 w4600 = true := by rfl
private def w4800 : List ℕ := [0, 1, 8, 2, 16, 8, 0, 1, 5, 0, 1, 0, 1, 37, 0, 0, 1, 2, 2, 4, 3, 0, 1, 12, 0, 1, 5, 2, 7, 5, 0, 1, 6, 2, 4, 6, 3, 7, 0, 0, 1, 2, 2, 7, 0, 1, 13, 2, 0, 1, 3, 2, 7, 5, 3, 10, 9, 8, 4, 0, 0, 1, 2, 2, 10, 3, 0, 1, 15, 0, 1, 0, 1, 22, 0, 1, 4, 2, 12, 4, 3, 4, 43, 0, 0, 1, 2, 2, 7, 3, 0, 1, 6, 0, 1, 0, 1, 7, 2, 3, 4, 0, 1, 4, 2, 0, 1, 3, 0, 1, 5, 2, 7, 15, 0, 1, 0, 1, 4, 0, 1, 7, 2, 5, 4, 0, 1, 22, 0, 0, 1, 2, 2, 7, 3, 0, 1, 6, 2, 4, 5, 0, 1, 0, 1, 4, 2, 3, 10, 3, 0, 1, 8, 0, 1, 8, 2, 7, 5, 3, 4, 0, 1, 4, 0, 0, 1, 2, 2, 7, 0, 1, 22, 2, 0, 1, 3, 2, 7, 5, 3, 7, 6, 0, 1, 5, 0, 1, 9, 2, 10, 6, 3, 4, 11, 6, 4, 8, 5, 13]
set_option maxRecDepth 8000 in
private lemma chk4800 : checkRange 4800 w4800 = true := by rfl
private def w5000 : List ℕ := [8, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 8000 in
private lemma chk5000 : checkRange 5000 w5000 = true := by rfl

private lemma solve_from_range {lo n : ℕ} {W : List ℕ}
    (hlo : lo ≤ n / 2) (hhi : n / 2 < lo + 200) (hodd : n % 2 = 1) (h5 : 5 ≤ n) (hle : n ≤ 10004)
    (hchk : checkRange lo W = true) :
    ∃ m p : ℕ, Nat.Prime p ∧ n = m ^ 2 + m + p := by
  unfold checkRange at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk (n / 2 - lo) (List.mem_range.mpr (by omega))
  have hk : lo + (n / 2 - lo) = n / 2 := by omega
  have hn : 2 * (n / 2) + 1 = n := by omega
  simp only [hk, hn, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h_lt | h_gt) | hok
  · omega
  · omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    set m := W.getD (n / 2 - lo) 0
    exact ⟨m, n - (m ^ 2 + m), isPrimeB_sound (by omega) hok.2, by omega⟩

end OMA.P_oeis_a020735_R2_H1

theorem OMA.solution : OMA.R_oeis_a020735_R2.H1 := by
  intro n hodd h5 hle
  by_cases h_2600 : n / 2 < 2600
  ·
    by_cases h_1200 : n / 2 < 1200
    ·
      by_cases h_600 : n / 2 < 600
      ·
        by_cases h_200 : n / 2 < 200
        ·
          exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk0
        ·
          by_cases h_400 : n / 2 < 400
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk200
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk400
      ·
        by_cases h_800 : n / 2 < 800
        ·
          exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk600
        ·
          by_cases h_1000 : n / 2 < 1000
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk800
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk1000
    ·
      by_cases h_1800 : n / 2 < 1800
      ·
        by_cases h_1400 : n / 2 < 1400
        ·
          exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk1200
        ·
          by_cases h_1600 : n / 2 < 1600
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk1400
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk1600
      ·
        by_cases h_2200 : n / 2 < 2200
        ·
          by_cases h_2000 : n / 2 < 2000
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk1800
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk2000
        ·
          by_cases h_2400 : n / 2 < 2400
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk2200
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk2400
  ·
    by_cases h_3800 : n / 2 < 3800
    ·
      by_cases h_3200 : n / 2 < 3200
      ·
        by_cases h_2800 : n / 2 < 2800
        ·
          exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk2600
        ·
          by_cases h_3000 : n / 2 < 3000
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk2800
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk3000
      ·
        by_cases h_3400 : n / 2 < 3400
        ·
          exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk3200
        ·
          by_cases h_3600 : n / 2 < 3600
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk3400
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk3600
    ·
      by_cases h_4400 : n / 2 < 4400
      ·
        by_cases h_4000 : n / 2 < 4000
        ·
          exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk3800
        ·
          by_cases h_4200 : n / 2 < 4200
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk4000
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk4200
      ·
        by_cases h_4800 : n / 2 < 4800
        ·
          by_cases h_4600 : n / 2 < 4600
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk4400
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk4600
        ·
          by_cases h_5000 : n / 2 < 5000
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk4800
          ·
            exact OMA.P_oeis_a020735_R2_H1.solve_from_range (by omega) (by omega) hodd h5 hle OMA.P_oeis_a020735_R2_H1.chk5000
