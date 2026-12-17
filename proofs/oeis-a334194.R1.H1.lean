import OMAReductions.R_oeis_a334194_R1

namespace OMA.P_oeis_a334194_R1_H1

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13]

private def isPrime251 (m : ℕ) : Bool :=
  decide (2 ≤ m) && smallPrimes.all (fun p => decide (p = m) || decide (m % p ≠ 0))

private lemma prime_mem_smallPrimes {d : ℕ} (hd : d.Prime) (hle : d ≤ 15) : d ∈ smallPrimes := by
  have hd2 : 2 ≤ d := hd.two_le
  interval_cases d
  all_goals first | (exact absurd hd (by decide)) | (simp [smallPrimes])

private lemma isPrime251_sound {m : ℕ} (hm : m ≤ 251) (h : isPrime251 m = true) : m.Prime := by
  simp only [isPrime251, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨hm2, hall⟩ := h
  by_contra hnp
  have hd_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hd_lt : m.minFac < m := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun heq => by
    rw [heq] at hd_prime; exact hnp hd_prime)
  have hd_sq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hd_le : m.minFac ≤ 15 := by nlinarith
  have hd_mem : m.minFac ∈ smallPrimes := prime_mem_smallPrimes hd_prime hd_le
  rcases hall m.minFac hd_mem with heq | hmod
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hd_dvd)

private def prevP (n : ℕ) : ℕ :=
  ((List.range n).reverse.find? isPrime251).getD 2

private def nextP (n : ℕ) : ℕ :=
  ((List.range 252).find? (fun q => decide (n < q) && isPrime251 q)).getD 251

private def checkAll : Bool :=
  (List.range 251).all fun n =>
    decide (n < 3) || decide (n = 7) || decide (n = 23) ||
      (let p := prevP n
       let q := nextP n
       decide (p ≤ 251) && decide (q ≤ 251) && isPrime251 p && isPrime251 q &&
       decide (p < n) && decide (n < q) && decide ((n - p) * (q - n) < n))

set_option maxRecDepth 4000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a334194_R1_H1

theorem OMA.solution : OMA.R_oeis_a334194_R1.H1 := by
  intro n hle h3 h7 h23 p q hp hq hpn hnq hno_l hno_r
  have hchk := OMA.P_oeis_a334194_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a334194_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have hn_mem : n ∈ List.range 251 := List.mem_range.mpr (by omega)
  have h1 := hchk n hn_mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
  have h2 :
      ((((((OMA.P_oeis_a334194_R1_H1.prevP n ≤ 251 ∧
            OMA.P_oeis_a334194_R1_H1.nextP n ≤ 251) ∧
            OMA.P_oeis_a334194_R1_H1.isPrime251 (OMA.P_oeis_a334194_R1_H1.prevP n) = true) ∧
            OMA.P_oeis_a334194_R1_H1.isPrime251 (OMA.P_oeis_a334194_R1_H1.nextP n) = true) ∧
            OMA.P_oeis_a334194_R1_H1.prevP n < n) ∧
            n < OMA.P_oeis_a334194_R1_H1.nextP n) ∧
            (n - OMA.P_oeis_a334194_R1_H1.prevP n) * (OMA.P_oeis_a334194_R1_H1.nextP n - n) < n) := by
    rcases h1 with ((hlt | heq7) | heq23) | hok
    · omega
    · exact absurd heq7 h7
    · exact absurd heq23 h23
    · exact hok
  obtain ⟨⟨⟨⟨⟨⟨hp0_le, hq0_le⟩, hp0_b⟩, hq0_b⟩, hp0_lt⟩, hq0_gt⟩, hprod⟩ := h2
  set p0 := OMA.P_oeis_a334194_R1_H1.prevP n
  set q0 := OMA.P_oeis_a334194_R1_H1.nextP n
  have hp0 : p0.Prime := OMA.P_oeis_a334194_R1_H1.isPrime251_sound hp0_le hp0_b
  have hq0 : q0.Prime := OMA.P_oeis_a334194_R1_H1.isPrime251_sound hq0_le hq0_b
  have hp0_le_p : p0 ≤ p := by
    by_contra hlt
    exact hno_l p0 (by omega) hp0_lt hp0
  have hq_le_q0 : q ≤ q0 := by
    by_contra hlt
    exact hno_r q0 hq0_gt (by omega) hq0
  have hmul : (n - p) * (q - n) ≤ (n - p0) * (q0 - n) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega
