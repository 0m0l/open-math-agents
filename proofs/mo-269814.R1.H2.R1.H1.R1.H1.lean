import OMAReductions.R_mo_269814_R1_H2_R1_H1_R1

-- Write n+2 as a sum of two primes, then take totients.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 6*i+0 = x.totient + y.totient

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases34 (i : ℕ) (lo : 34 ≤ i) (hi : i ≤ 43) : Row i := by
  interval_cases i
  · exact ⟨7, 199, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 199)]⟩
  · exact ⟨13, 199, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 199)]⟩
  · exact ⟨7, 211, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 211)]⟩
  · exact ⟨13, 211, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 211)]⟩
  · exact ⟨3, 227, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 227)]⟩
  · exact ⟨3, 233, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 233)]⟩
  · exact ⟨3, 239, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 239)]⟩
  · exact ⟨7, 241, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 241)]⟩
  · exact ⟨3, 251, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 251)]⟩
  · exact ⟨3, 257, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 257)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases44 (i : ℕ) (lo : 44 ≤ i) (hi : i ≤ 53) : Row i := by
  interval_cases i
  · exact ⟨3, 263, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 263)]⟩
  · exact ⟨3, 269, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 269)]⟩
  · exact ⟨7, 271, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 271)]⟩
  · exact ⟨3, 281, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 281)]⟩
  · exact ⟨7, 283, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 283)]⟩
  · exact ⟨3, 293, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 293)]⟩
  · exact ⟨19, 283, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 283)]⟩
  · exact ⟨31, 277, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 277)]⟩
  · exact ⟨3, 311, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 311)]⟩
  · exact ⟨3, 317, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 317)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases54 (i : ℕ) (lo : 54 ≤ i) (hi : i ≤ 63) : Row i := by
  interval_cases i
  · exact ⟨13, 313, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 313)]⟩
  · exact ⟨19, 313, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 313)]⟩
  · exact ⟨7, 331, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 331)]⟩
  · exact ⟨7, 337, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 337)]⟩
  · exact ⟨3, 347, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 347)]⟩
  · exact ⟨3, 353, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 353)]⟩
  · exact ⟨3, 359, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 359)]⟩
  · exact ⟨19, 349, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 349)]⟩
  · exact ⟨7, 367, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 367)]⟩
  · exact ⟨7, 373, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 373)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases64 (i : ℕ) (lo : 64 ≤ i) (hi : i ≤ 73) : Row i := by
  interval_cases i
  · exact ⟨3, 383, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 383)]⟩
  · exact ⟨3, 389, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 389)]⟩
  · exact ⟨19, 379, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 379)]⟩
  · exact ⟨3, 401, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 401)]⟩
  · exact ⟨13, 397, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 397)]⟩
  · exact ⟨7, 409, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 409)]⟩
  · exact ⟨3, 419, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 419)]⟩
  · exact ⟨7, 421, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 421)]⟩
  · exact ⟨3, 431, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 431)]⟩
  · exact ⟨7, 433, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 433)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases74 (i : ℕ) (lo : 74 ≤ i) (hi : i ≤ 83) : Row i := by
  interval_cases i
  · exact ⟨3, 443, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 443)]⟩
  · exact ⟨3, 449, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 449)]⟩
  · exact ⟨19, 439, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 439)]⟩
  · exact ⟨3, 461, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 461)]⟩
  · exact ⟨3, 467, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 467)]⟩
  · exact ⟨13, 463, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 463)]⟩
  · exact ⟨3, 479, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 479)]⟩
  · exact ⟨31, 457, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 457)]⟩
  · exact ⟨3, 491, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 491)]⟩
  · exact ⟨13, 487, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 487)]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 34 ≤ i) (hi : i ≤ 83) : Row i := by
  by_cases hb34 : i ≤ 43
  · exact cases34 i (by omega) hb34
  by_cases hb44 : i ≤ 53
  · exact cases44 i (by omega) hb44
  by_cases hb54 : i ≤ 63
  · exact cases54 i (by omega) hb54
  by_cases hb64 : i ≤ 73
  · exact cases64 i (by omega) hb64
  exact cases74 i (by omega) hi

theorem OMA.solution : OMA.R_mo_269814_R1_H2_R1_H1_R1.H1 := by
  intro n hm hl hh he
  obtain ⟨j,hj⟩ := he
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rwa [show 6*(n/6)+0 = n by omega] at h
