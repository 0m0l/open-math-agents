import OMAReductions.R_oeis_a073411_R2_H1_R1_H2_R1

-- A nonzero symmetric offset gives a pair of distinct odd primes.
private abbrev Row (i : ℕ) : Prop :=
  let n := 6 * i + 1
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ Odd a ∧ Odd b ∧ a ≠ b ∧ a+b=2*n

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases26 (i : ℕ) (lo : 26 ≤ i) (hi : i ≤ 40) : Row i := by
  interval_cases i
  · exact ⟨151, 163, by norm_num [Nat.odd_iff]⟩
  · exact ⟨127, 199, by norm_num [Nat.odd_iff]⟩
  · exact ⟨157, 181, by norm_num [Nat.odd_iff]⟩
  · exact ⟨157, 193, by norm_num [Nat.odd_iff]⟩
  · exact ⟨163, 199, by norm_num [Nat.odd_iff]⟩
  · exact ⟨181, 193, by norm_num [Nat.odd_iff]⟩
  · exact ⟨163, 223, by norm_num [Nat.odd_iff]⟩
  · exact ⟨157, 241, by norm_num [Nat.odd_iff]⟩
  · exact ⟨199, 211, by norm_num [Nat.odd_iff]⟩
  · exact ⟨199, 223, by norm_num [Nat.odd_iff]⟩
  · exact ⟨211, 223, by norm_num [Nat.odd_iff]⟩
  · exact ⟨163, 283, by norm_num [Nat.odd_iff]⟩
  · exact ⟨181, 277, by norm_num [Nat.odd_iff]⟩
  · exact ⟨229, 241, by norm_num [Nat.odd_iff]⟩
  · exact ⟨211, 271, by norm_num [Nat.odd_iff]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases41 (i : ℕ) (lo : 41 ≤ i) (hi : i ≤ 55) : Row i := by
  interval_cases i
  · exact ⟨223, 271, by norm_num [Nat.odd_iff]⟩
  · exact ⟨229, 277, by norm_num [Nat.odd_iff]⟩
  · exact ⟨241, 277, by norm_num [Nat.odd_iff]⟩
  · exact ⟨223, 307, by norm_num [Nat.odd_iff]⟩
  · exact ⟨229, 313, by norm_num [Nat.odd_iff]⟩
  · exact ⟨271, 283, by norm_num [Nat.odd_iff]⟩
  · exact ⟨229, 337, by norm_num [Nat.odd_iff]⟩
  · exact ⟨271, 307, by norm_num [Nat.odd_iff]⟩
  · exact ⟨283, 307, by norm_num [Nat.odd_iff]⟩
  · exact ⟨271, 331, by norm_num [Nat.odd_iff]⟩
  · exact ⟨283, 331, by norm_num [Nat.odd_iff]⟩
  · exact ⟨277, 349, by norm_num [Nat.odd_iff]⟩
  · exact ⟨307, 331, by norm_num [Nat.odd_iff]⟩
  · exact ⟨313, 337, by norm_num [Nat.odd_iff]⟩
  · exact ⟨313, 349, by norm_num [Nat.odd_iff]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases56 (i : ℕ) (lo : 56 ≤ i) (hi : i ≤ 70) : Row i := by
  interval_cases i
  · exact ⟨307, 367, by norm_num [Nat.odd_iff]⟩
  · exact ⟨337, 349, by norm_num [Nat.odd_iff]⟩
  · exact ⟨331, 367, by norm_num [Nat.odd_iff]⟩
  · exact ⟨337, 373, by norm_num [Nat.odd_iff]⟩
  · exact ⟨349, 373, by norm_num [Nat.odd_iff]⟩
  · exact ⟨337, 397, by norm_num [Nat.odd_iff]⟩
  · exact ⟨367, 379, by norm_num [Nat.odd_iff]⟩
  · exact ⟨349, 409, by norm_num [Nat.odd_iff]⟩
  · exact ⟨373, 397, by norm_num [Nat.odd_iff]⟩
  · exact ⟨373, 409, by norm_num [Nat.odd_iff]⟩
  · exact ⟨373, 421, by norm_num [Nat.odd_iff]⟩
  · exact ⟨397, 409, by norm_num [Nat.odd_iff]⟩
  · exact ⟨397, 421, by norm_num [Nat.odd_iff]⟩
  · exact ⟨409, 421, by norm_num [Nat.odd_iff]⟩
  · exact ⟨409, 433, by norm_num [Nat.odd_iff]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases71 (i : ℕ) (lo : 71 ≤ i) (hi : i ≤ 75) : Row i := by
  interval_cases i
  · exact ⟨421, 433, by norm_num [Nat.odd_iff]⟩
  · exact ⟨409, 457, by norm_num [Nat.odd_iff]⟩
  · exact ⟨421, 457, by norm_num [Nat.odd_iff]⟩
  · exact ⟨433, 457, by norm_num [Nat.odd_iff]⟩
  · exact ⟨439, 463, by norm_num [Nat.odd_iff]⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 26 ≤ i) (hi : i ≤ 75) : Row i := by
  by_cases hb26 : i ≤ 40
  · exact cases26 i (by omega) hb26
  by_cases hb41 : i ≤ 55
  · exact cases41 i (by omega) hb41
  by_cases hb56 : i ≤ 70
  · exact cases56 i (by omega) hb56
  exact cases71 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a073411_R2_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hp hm _ _
  obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
  have he : n = 6 * (n / 6) + 1 := by omega
  have h := allCases (n / 6) (by omega) (by omega)
  unfold Row at h
  rw [← he] at h
  exact h
