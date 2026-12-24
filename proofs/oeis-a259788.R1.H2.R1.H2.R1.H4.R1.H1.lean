import OMAReductions.R_oeis_a259788_R1_H2_R1_H2_R1_H4_R1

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
theorem OMA.solution : OMA.R_oeis_a259788_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n ha hb
  by_cases h6501 : n ≤ 12982
  · exact ⟨12983, by omega, by omega, 6491, by norm_num, rfl, cert 12983 (by decide +kernel)⟩
  by_cases h12983 : n ≤ 25918
  · exact ⟨25919, by omega, by omega, 12959, cert 12959 (by decide +kernel), rfl, cert 25919 (by decide +kernel)⟩
  by_cases h25919 : n ≤ 51826
  · exact ⟨51827, by omega, by omega, 25913, cert 25913 (by decide +kernel), rfl, cert 51827 (by decide +kernel)⟩
  by_cases h51827 : n ≤ 103318
  · exact ⟨103319, by omega, by omega, 51659, cert 51659 (by decide +kernel), rfl, cert 103319 (by decide +kernel)⟩
  by_cases h103319 : n ≤ 206182
  · exact ⟨206183, by omega, by omega, 103091, cert 103091 (by decide +kernel), rfl, cert 206183 (by decide +kernel)⟩
  by_cases h206183 : n ≤ 412066
  · exact ⟨412067, by omega, by omega, 206033, cert 206033 (by decide +kernel), rfl, cert 412067 (by decide +kernel)⟩
  by_cases h412067 : n ≤ 824062
  · exact ⟨824063, by omega, by omega, 412031, cert 412031 (by decide +kernel), rfl, cert 824063 (by decide +kernel)⟩
  by_cases h824063 : n ≤ 1647598
  · exact ⟨1647599, by omega, by omega, 823799, cert 823799 (by decide +kernel), rfl, cert 1647599 (by decide +kernel)⟩
  by_cases h1647599 : n ≤ 3294502
  · exact ⟨3294503, by omega, by omega, 1647251, cert 1647251 (by decide +kernel), rfl, cert 3294503 (by decide +kernel)⟩
  by_cases h3294503 : n ≤ 6588982
  · exact ⟨6588983, by omega, by omega, 3294491, cert 3294491 (by decide +kernel), rfl, cert 6588983 (by decide +kernel)⟩
  by_cases h6588983 : n ≤ 13177726
  · exact ⟨13177727, by omega, by omega, 6588863, cert 6588863 (by decide +kernel), rfl, cert 13177727 (by decide +kernel)⟩
  by_cases h13177727 : n ≤ 26355346
  · exact ⟨26355347, by omega, by omega, 13177673, cert 13177673 (by decide +kernel), rfl, cert 26355347 (by decide +kernel)⟩
  by_cases h26355347 : n ≤ 52710682
  · exact ⟨52710683, by omega, by omega, 26355341, cert 26355341 (by decide +kernel), rfl, cert 52710683 (by decide +kernel)⟩
  omega
