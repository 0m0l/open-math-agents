import OMAReductions.R_oeis_a391563_R1

namespace OMA.P_oeis_a391563_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def isPrime300 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 17) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma isPrime300_sound {v : ℕ} (hv : v ≤ 300) (h : isPrime300 v = true) : v.Prime := by
  simp only [isPrime300, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hv2, hall⟩ := h
  by_contra hnp
  have hd_prime : v.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : v.minFac ∣ v := Nat.minFac_dvd v
  have hd_lt : v.minFac < v := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : v.minFac ^ 2 ≤ v := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : v.minFac ≤ 17 := by nlinarith
  have hd_mem : v.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall v.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def primes300 : List ℕ :=
  (List.range 301).filter isPrime300

private def rev10 (r : ℕ) : ℕ :=
  if r < 10 then r
  else if r < 100 then (r % 10) * 10 + (r / 10)
  else (r % 10) * 100 + ((r / 10) % 10) * 10 + (r / 100)

private lemma rev10_eq {r : ℕ} (hr1 : 1 ≤ r) (hr : r < 1000) :
    Nat.ofDigits 10 (Nat.digits 10 r).reverse = rev10 r := by
  by_cases h1 : r < 10
  · simp [rev10, h1, Nat.digits_of_lt 10 r (by omega) h1]
  · by_cases h2 : r < 100
    · have hq : r / 10 < 10 := by omega
      have hq0 : r / 10 ≠ 0 := by omega
      have hd : Nat.digits 10 r = r % 10 :: [r / 10] := by
        rw [Nat.digits_def' (by omega) (by omega), Nat.digits_of_lt 10 (r / 10) hq0 hq]
      simp [rev10, h1, h2, hd, Nat.ofDigits]
      ring
    · have hq1 : r / 10 ≠ 0 := by omega
      have hq2 : r / 100 ≠ 0 := by omega
      have hq2_lt : r / 100 < 10 := by omega
      have hd : Nat.digits 10 r = r % 10 :: (r / 10) % 10 :: [r / 100] := by
        rw [Nat.digits_def' (by omega) (by omega)]
        rw [Nat.digits_def' (by omega) (by omega)]
        have hdiv : r / 10 / 10 = r / 100 := by omega
        rw [hdiv, Nat.digits_of_lt 10 (r / 100) hq2 hq2_lt]
      simp [rev10, h1, h2, hd, Nat.ofDigits]
      ring

private def checkAll : Bool :=
  (List.range 301).all fun n =>
    decide (n < 12) ||
      primes300.any fun r =>
        let rv := rev10 r
        decide (rv + 2 ≤ n) && isPrime300 (n - rv)

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a391563_R1_H1

theorem OMA.solution : OMA.R_oeis_a391563_R1.H1 := by
  intro n hle h12
  have hchk := OMA.P_oeis_a391563_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a391563_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h1
  rcases h1 with hlt12 | ⟨r, hr_mem, hle_rv, hp_b⟩
  · omega
  · simp only [OMA.P_oeis_a391563_R1_H1.primes300, List.mem_filter, List.mem_range] at hr_mem
    have hr_prime : r.Prime := OMA.P_oeis_a391563_R1_H1.isPrime300_sound (by omega) hr_mem.2
    have hp_prime : (n - OMA.P_oeis_a391563_R1_H1.rev10 r).Prime :=
      OMA.P_oeis_a391563_R1_H1.isPrime300_sound (by omega) hp_b
    refine ⟨n - OMA.P_oeis_a391563_R1_H1.rev10 r, r, hp_prime, hr_prime, ?_⟩
    rw [OMA.P_oeis_a391563_R1_H1.rev10_eq (by have := hr_prime.two_le; omega) (by omega)]
    omega
