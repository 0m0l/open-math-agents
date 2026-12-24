import OMAReductions.R_oeis_a088018_R1_H2_R1_H2_R1_H4_R1

private theorem factorTest (x k : ℕ) (hx : 1 < x) (hb : x ≤ k*k)
    (hg : Nat.gcd x k.factorial = 1) : x.Prime := by
  by_contra hn
  have he := Nat.minFac_sq_le_self (by omega : 0 < x) hn
  have hl : x.minFac ≤ k := by nlinarith
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial hp.pos hl)
  rw [hg] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

private theorem cert (p : ℕ) (h : 1 < p ∧ p ≤ 67108864 ∧ Nat.gcd p (Nat.factorial 8192) = 1) :
    p.Prime := factorTest p 8192 h.1 h.2.1 h.2.2

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem OMA.solution : OMA.R_oeis_a088018_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n ha hb
  by_cases h10001 : n ≤ 19991
  · exact ⟨19991, by omega, by omega, cert 19991 (by decide +kernel), cert 19993 (by decide +kernel)⟩
  by_cases h19992 : n ≤ 39839
  · exact ⟨39839, by omega, by omega, cert 39839 (by decide +kernel), cert 39841 (by decide +kernel)⟩
  by_cases h39840 : n ≤ 79631
  · exact ⟨79631, by omega, by omega, cert 79631 (by decide +kernel), cert 79633 (by decide +kernel)⟩
  by_cases h79632 : n ≤ 159191
  · exact ⟨159191, by omega, by omega, cert 159191 (by decide +kernel), cert 159193 (by decide +kernel)⟩
  by_cases h159192 : n ≤ 318347
  · exact ⟨318347, by omega, by omega, cert 318347 (by decide +kernel), cert 318349 (by decide +kernel)⟩
  by_cases h318348 : n ≤ 636539
  · exact ⟨636539, by omega, by omega, cert 636539 (by decide +kernel), cert 636541 (by decide +kernel)⟩
  by_cases h636540 : n ≤ 1273037
  · exact ⟨1273037, by omega, by omega, cert 1273037 (by decide +kernel), cert 1273039 (by decide +kernel)⟩
  by_cases h1273038 : n ≤ 2545889
  · exact ⟨2545889, by omega, by omega, cert 2545889 (by decide +kernel), cert 2545891 (by decide +kernel)⟩
  by_cases h2545890 : n ≤ 5091767
  · exact ⟨5091767, by omega, by omega, cert 5091767 (by decide +kernel), cert 5091769 (by decide +kernel)⟩
  by_cases h5091768 : n ≤ 10183421
  · exact ⟨10183421, by omega, by omega, cert 10183421 (by decide +kernel), cert 10183423 (by decide +kernel)⟩
  by_cases h10183422 : n ≤ 20366639
  · exact ⟨20366639, by omega, by omega, cert 20366639 (by decide +kernel), cert 20366641 (by decide +kernel)⟩
  by_cases h20366640 : n ≤ 40732889
  · exact ⟨40732889, by omega, by omega, cert 40732889 (by decide +kernel), cert 40732891 (by decide +kernel)⟩
  omega
