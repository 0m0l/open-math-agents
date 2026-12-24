import OMAReductions.R_mo_269814_R1_H2_R1_H3_R1

-- Write n+2 as a sum of two primes, then take totients.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 6*i+2 = x.totient + y.totient

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases34 (i : ℕ) (lo : 34 ≤ i) (hi : i ≤ 43) : Row i := by
  interval_cases i
  · exact ⟨11, 197, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 197)]⟩
  · exact ⟨3, 211, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 211)]⟩
  · exact ⟨23, 197, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 197)]⟩
  · exact ⟨3, 223, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 223)]⟩
  · exact ⟨3, 229, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 229)]⟩
  · exact ⟨5, 233, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 233)]⟩
  · exact ⟨3, 241, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 241)]⟩
  · exact ⟨11, 239, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 239)]⟩
  · exact ⟨5, 251, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 251)]⟩
  · exact ⟨5, 257, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 257)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases44 (i : ℕ) (lo : 44 ≤ i) (hi : i ≤ 53) : Row i := by
  interval_cases i
  · exact ⟨5, 263, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 263)]⟩
  · exact ⟨3, 271, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 271)]⟩
  · exact ⟨3, 277, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 277)]⟩
  · exact ⟨3, 283, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 283)]⟩
  · exact ⟨11, 281, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 281)]⟩
  · exact ⟨5, 293, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 293)]⟩
  · exact ⟨11, 293, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 293)]⟩
  · exact ⟨3, 307, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 307)]⟩
  · exact ⟨3, 313, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 313)]⟩
  · exact ⟨5, 317, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 317)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases54 (i : ℕ) (lo : 54 ≤ i) (hi : i ≤ 63) : Row i := by
  interval_cases i
  · exact ⟨11, 317, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 317)]⟩
  · exact ⟨3, 331, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 331)]⟩
  · exact ⟨3, 337, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 337)]⟩
  · exact ⟨29, 317, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 29), Nat.totient_prime (by norm_num : Nat.Prime 317)]⟩
  · exact ⟨3, 349, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 349)]⟩
  · exact ⟨5, 353, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 353)]⟩
  · exact ⟨5, 359, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 359)]⟩
  · exact ⟨3, 367, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 367)]⟩
  · exact ⟨3, 373, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 373)]⟩
  · exact ⟨3, 379, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 379)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases64 (i : ℕ) (lo : 64 ≤ i) (hi : i ≤ 73) : Row i := by
  interval_cases i
  · exact ⟨5, 383, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 383)]⟩
  · exact ⟨5, 389, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 389)]⟩
  · exact ⟨3, 397, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 397)]⟩
  · exact ⟨5, 401, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 401)]⟩
  · exact ⟨3, 409, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 409)]⟩
  · exact ⟨17, 401, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 401)]⟩
  · exact ⟨3, 421, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 421)]⟩
  · exact ⟨11, 419, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 419)]⟩
  · exact ⟨3, 433, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 433)]⟩
  · exact ⟨3, 439, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 439)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases74 (i : ℕ) (lo : 74 ≤ i) (hi : i ≤ 83) : Row i := by
  interval_cases i
  · exact ⟨5, 443, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 443)]⟩
  · exact ⟨5, 449, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 449)]⟩
  · exact ⟨3, 457, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 457)]⟩
  · exact ⟨3, 463, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 463)]⟩
  · exact ⟨5, 467, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 467)]⟩
  · exact ⟨11, 467, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 467)]⟩
  · exact ⟨5, 479, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 479)]⟩
  · exact ⟨3, 487, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 487)]⟩
  · exact ⟨5, 491, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 491)]⟩
  · exact ⟨3, 499, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 499)]⟩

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

theorem OMA.solution : OMA.R_mo_269814_R1_H2_R1_H3_R1.H1 := by
  intro n hm hl hh he
  obtain ⟨j,hj⟩ := he
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rwa [show 6*(n/6)+2 = n by omega] at h
