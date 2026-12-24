import OMAReductions.R_oeis_a073411_R2_H2_R1_H2_R1

-- A nonzero symmetric offset gives a pair of distinct odd primes.
private abbrev Row (i : ℕ) : Prop :=
  let n := 6 * i + 5
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a+b=2*n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases26 (i : ℕ) (lo : 26 ≤ i) (hi : i ≤ 40) : Row i := by
  interval_cases i
  · exact ⟨149, 173, by norm_num [Nat.odd_iff]⟩
  · exact ⟨137, 197, by norm_num [Nat.odd_iff]⟩
  · exact ⟨167, 179, by norm_num [Nat.odd_iff]⟩
  · exact ⟨167, 191, by norm_num [Nat.odd_iff]⟩
  · exact ⟨179, 191, by norm_num [Nat.odd_iff]⟩
  · exact ⟨149, 233, by norm_num [Nat.odd_iff]⟩
  · exact ⟨167, 227, by norm_num [Nat.odd_iff]⟩
  · exact ⟨179, 227, by norm_num [Nat.odd_iff]⟩
  · exact ⟨191, 227, by norm_num [Nat.odd_iff]⟩
  · exact ⟨197, 233, by norm_num [Nat.odd_iff]⟩
  · exact ⟨191, 251, by norm_num [Nat.odd_iff]⟩
  · exact ⟨197, 257, by norm_num [Nat.odd_iff]⟩
  · exact ⟨227, 239, by norm_num [Nat.odd_iff]⟩
  · exact ⟨227, 251, by norm_num [Nat.odd_iff]⟩
  · exact ⟨239, 251, by norm_num [Nat.odd_iff]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases41 (i : ℕ) (lo : 41 ≤ i) (hi : i ≤ 55) : Row i := by
  interval_cases i
  · exact ⟨239, 263, by norm_num [Nat.odd_iff]⟩
  · exact ⟨251, 263, by norm_num [Nat.odd_iff]⟩
  · exact ⟨257, 269, by norm_num [Nat.odd_iff]⟩
  · exact ⟨257, 281, by norm_num [Nat.odd_iff]⟩
  · exact ⟨269, 281, by norm_num [Nat.odd_iff]⟩
  · exact ⟨269, 293, by norm_num [Nat.odd_iff]⟩
  · exact ⟨281, 293, by norm_num [Nat.odd_iff]⟩
  · exact ⟨269, 317, by norm_num [Nat.odd_iff]⟩
  · exact ⟨281, 317, by norm_num [Nat.odd_iff]⟩
  · exact ⟨293, 317, by norm_num [Nat.odd_iff]⟩
  · exact ⟨269, 353, by norm_num [Nat.odd_iff]⟩
  · exact ⟨281, 353, by norm_num [Nat.odd_iff]⟩
  · exact ⟨293, 353, by norm_num [Nat.odd_iff]⟩
  · exact ⟨311, 347, by norm_num [Nat.odd_iff]⟩
  · exact ⟨317, 353, by norm_num [Nat.odd_iff]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases56 (i : ℕ) (lo : 56 ≤ i) (hi : i ≤ 70) : Row i := by
  interval_cases i
  · exact ⟨293, 389, by norm_num [Nat.odd_iff]⟩
  · exact ⟨311, 383, by norm_num [Nat.odd_iff]⟩
  · exact ⟨347, 359, by norm_num [Nat.odd_iff]⟩
  · exact ⟨317, 401, by norm_num [Nat.odd_iff]⟩
  · exact ⟨347, 383, by norm_num [Nat.odd_iff]⟩
  · exact ⟨359, 383, by norm_num [Nat.odd_iff]⟩
  · exact ⟨353, 401, by norm_num [Nat.odd_iff]⟩
  · exact ⟨347, 419, by norm_num [Nat.odd_iff]⟩
  · exact ⟨359, 419, by norm_num [Nat.odd_iff]⟩
  · exact ⟨389, 401, by norm_num [Nat.odd_iff]⟩
  · exact ⟨383, 419, by norm_num [Nat.odd_iff]⟩
  · exact ⟨383, 431, by norm_num [Nat.odd_iff]⟩
  · exact ⟨383, 443, by norm_num [Nat.odd_iff]⟩
  · exact ⟨389, 449, by norm_num [Nat.odd_iff]⟩
  · exact ⟨419, 431, by norm_num [Nat.odd_iff]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases71 (i : ℕ) (lo : 71 ≤ i) (hi : i ≤ 75) : Row i := by
  interval_cases i
  · exact ⟨419, 443, by norm_num [Nat.odd_iff]⟩
  · exact ⟨431, 443, by norm_num [Nat.odd_iff]⟩
  · exact ⟨419, 467, by norm_num [Nat.odd_iff]⟩
  · exact ⟨431, 467, by norm_num [Nat.odd_iff]⟩
  · exact ⟨449, 461, by norm_num [Nat.odd_iff]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 26 ≤ i) (hi : i ≤ 75) : Row i := by
  by_cases hb26 : i ≤ 40
  · exact cases26 i (by omega) hb26
  by_cases hb41 : i ≤ 55
  · exact cases41 i (by omega) hb41
  by_cases hb56 : i ≤ 70
  · exact cases56 i (by omega) hb56
  exact cases71 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a073411_R2_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hp hm _ _
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 6 * (n / 6) + 5 := by omega
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
