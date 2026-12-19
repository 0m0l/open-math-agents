import OMAReductions.R_oeis_a308411_R1

namespace OMA.P_oeis_a308411_R1_H1

open OMA.S_oeis_a308411

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13]

private def isPrime269 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 16) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma mem_smallPrimes_prime {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num

private lemma isPrime269_iff {v : ℕ} (hv : v ≤ 269) : isPrime269 v = true ↔ v.Prime := by
  constructor
  · intro h
    simp only [isPrime269, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true] at h
    obtain ⟨hv2, hall⟩ := h
    by_contra hnp
    have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
    have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
      rw [heq] at hd_prime; exact hnp hd_prime)
    have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
    have hd_le : v.minFac ≤ 16 := by nlinarith
    have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
    rcases hall v.minFac hd_mem with heq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)
  · intro hv_p
    simp only [isPrime269, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true]
    refine ⟨hv_p.two_le, fun p hp => ?_⟩
    by_cases hmod : v % p = 0
    · left
      have hdvd : p ∣ v := Nat.dvd_of_mod_eq_zero hmod
      rcases hv_p.eq_one_or_self_of_dvd p hdvd with h1 | hself
      · have := (mem_smallPrimes_prime hp).two_le; omega
      · exact hself
    · right; exact hmod

private def countFast : ℕ → ℕ
  | 0 => 0
  | n + 1 => countFast n + if isPrime269 n then 1 else 0

private lemma count_eq_countFast : ∀ m ≤ 270, Nat.count Nat.Prime m = countFast m
  | 0, _ => by simp [countFast]
  | n + 1, hle => by
    rw [Nat.count_succ, countFast, count_eq_countFast n (by omega)]
    have hiff : isPrime269 n = true ↔ n.Prime := isPrime269_iff (by omega)
    by_cases hp : n.Prime
    · simp [hp, hiff.mpr hp]
    · have hf : isPrime269 n = false := by
        cases h : isPrime269 n
        · rfl
        · exact absurd (hiff.mp h) hp
      simp [hp, hf]

private def primes57 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269]

private def checkPrimes : Bool :=
  (List.range 57).all fun idx =>
    let p := primes57.getD idx 0
    decide (p ≤ 269) && isPrime269 p && decide (countFast p = idx)

set_option maxRecDepth 4000 in
private lemma checkPrimes_eq : checkPrimes = true := by rfl

private lemma pr_eq_primes57 {k : ℕ} (hk1 : 1 ≤ k) (hk57 : k ≤ 57) :
    pr k = primes57.getD (k - 1) 0 := by
  have hchk := checkPrimes_eq
  unfold checkPrimes at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk (k - 1) (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp_le, hp_b⟩, hcnt⟩ := h
  set p := primes57.getD (k - 1) 0
  have hp : p.Prime := (isPrime269_iff hp_le).mp hp_b
  have hcnt' : Nat.count Nat.Prime p = k - 1 := by
    rw [count_eq_countFast p (by omega), hcnt]
  unfold pr
  rw [← hcnt', Nat.nth_count hp]

private def sFast : ℕ → ℤ
  | 0 => 0
  | k + 1 => (primes57.getD k 0 : ℤ) - sFast k

private lemma s_succ (k : ℕ) : s (k + 1) = (pr (k + 1) : ℤ) - s k := by
  unfold s
  rw [Finset.sum_Icc_succ_top (by omega)]
  have h1 : (-1 : ℤ) ^ (k + 1 - (k + 1)) * (pr (k + 1) : ℤ) = (pr (k + 1) : ℤ) := by simp
  rw [h1]
  have h2 : ∑ m ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - m) * (pr m : ℤ) =
      - ∑ m ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - m) * (pr m : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    have hsub : k + 1 - m = (k - m) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  rw [h2]
  ring

private lemma s_eq_sFast : ∀ k ≤ 57, s k = sFast k
  | 0, _ => by simp [s, sFast]
  | k + 1, hle => by
    rw [s_succ, sFast, s_eq_sFast k (by omega), pr_eq_primes57 (by omega) hle]
    simp

private def checkAll : Bool :=
  (List.range 226).all fun n =>
    decide (n ≤ 1) ||
      (List.range 9).any fun i =>
        (List.range 6).any fun j =>
          (List.range 57).any fun k0 =>
            decide ((n : ℤ) = (2 : ℤ) ^ i * (3 : ℤ) ^ j + sFast (k0 + 1))

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a308411_R1_H1

theorem OMA.solution : OMA.R_oeis_a308411_R1.H1 := by
  intro n h1 hle
  have hchk := OMA.P_oeis_a308411_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a308411_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
  rcases h with hle1 | ⟨i, _, j, _, k0, hk0, heq⟩
  · omega
  · refine ⟨i, j, k0 + 1, by omega, ?_⟩
    rw [OMA.P_oeis_a308411_R1_H1.s_eq_sFast (k0 + 1) (by omega)]
    exact heq
