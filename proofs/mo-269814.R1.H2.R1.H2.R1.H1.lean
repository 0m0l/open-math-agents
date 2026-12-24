import OMAReductions.R_mo_269814_R1_H2_R1_H2_R1

-- Write n+2 as a sum of two primes, then take totients.
private abbrev Row (i : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 6*i+4 = x.totient + y.totient

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases33 (i : ℕ) (lo : 33 ≤ i) (hi : i ≤ 42) : Row i := by
  interval_cases i
  · exact ⟨5, 199, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 199)]⟩
  · exact ⟨11, 199, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 199)]⟩
  · exact ⟨5, 211, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 211)]⟩
  · exact ⟨11, 211, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 211)]⟩
  · exact ⟨5, 223, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 223)]⟩
  · exact ⟨5, 229, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 229)]⟩
  · exact ⟨7, 233, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 233)]⟩
  · exact ⟨5, 241, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 241)]⟩
  · exact ⟨11, 241, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 241)]⟩
  · exact ⟨7, 251, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 251)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases43 (i : ℕ) (lo : 43 ≤ i) (hi : i ≤ 52) : Row i := by
  interval_cases i
  · exact ⟨7, 257, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 257)]⟩
  · exact ⟨7, 263, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 263)]⟩
  · exact ⟨5, 271, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 271)]⟩
  · exact ⟨5, 277, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 277)]⟩
  · exact ⟨5, 283, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 283)]⟩
  · exact ⟨11, 283, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 283)]⟩
  · exact ⟨7, 293, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 293)]⟩
  · exact ⟨13, 293, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 293)]⟩
  · exact ⟨5, 307, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 307)]⟩
  · exact ⟨5, 313, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 313)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases53 (i : ℕ) (lo : 53 ≤ i) (hi : i ≤ 62) : Row i := by
  interval_cases i
  · exact ⟨7, 317, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 317)]⟩
  · exact ⟨13, 317, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 317)]⟩
  · exact ⟨5, 331, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 331)]⟩
  · exact ⟨5, 337, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 337)]⟩
  · exact ⟨11, 337, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 337)]⟩
  · exact ⟨5, 349, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 349)]⟩
  · exact ⟨7, 353, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 353)]⟩
  · exact ⟨7, 359, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 359)]⟩
  · exact ⟨5, 367, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 367)]⟩
  · exact ⟨5, 373, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 373)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases63 (i : ℕ) (lo : 63 ≤ i) (hi : i ≤ 72) : Row i := by
  interval_cases i
  · exact ⟨5, 379, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 379)]⟩
  · exact ⟨7, 383, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 383)]⟩
  · exact ⟨7, 389, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 389)]⟩
  · exact ⟨5, 397, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 397)]⟩
  · exact ⟨7, 401, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 401)]⟩
  · exact ⟨5, 409, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 409)]⟩
  · exact ⟨11, 409, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 409)]⟩
  · exact ⟨5, 421, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 421)]⟩
  · exact ⟨11, 421, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 421)]⟩
  · exact ⟨5, 433, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 433)]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases73 (i : ℕ) (lo : 73 ≤ i) (hi : i ≤ 82) : Row i := by
  interval_cases i
  · exact ⟨5, 439, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 439)]⟩
  · exact ⟨7, 443, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 443)]⟩
  · exact ⟨7, 449, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 449)]⟩
  · exact ⟨5, 457, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 457)]⟩
  · exact ⟨5, 463, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 463)]⟩
  · exact ⟨7, 467, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 467)]⟩
  · exact ⟨13, 467, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 467)]⟩
  · exact ⟨7, 479, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 479)]⟩
  · exact ⟨5, 487, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 487)]⟩
  · exact ⟨7, 491, by decide, by decide, by rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 491)]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 33 ≤ i) (hi : i ≤ 82) : Row i := by
  by_cases hb33 : i ≤ 42
  · exact cases33 i (by omega) hb33
  by_cases hb43 : i ≤ 52
  · exact cases43 i (by omega) hb43
  by_cases hb53 : i ≤ 62
  · exact cases53 i (by omega) hb53
  by_cases hb63 : i ≤ 72
  · exact cases63 i (by omega) hb63
  exact cases73 i (by omega) hi

theorem OMA.solution : OMA.R_mo_269814_R1_H2_R1_H2_R1.H1 := by
  intro n hm hl hh he
  obtain ⟨j,hj⟩ := he
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rwa [show 6*(n/6)+4 = n by omega] at h
