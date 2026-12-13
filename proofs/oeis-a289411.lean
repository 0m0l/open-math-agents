import OMAStatements.S_oeis_a289411

open OMA.S_oeis_a289411 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289411.main := by
  have ds (q d : ℕ) (hd : d < 10) : A007953 (10 * q + d) = A007953 q + d := by
    unfold A007953
    rcases Nat.eq_zero_or_pos (10 * q + d) with h | h
    · obtain ⟨rfl, rfl⟩ : q = 0 ∧ d = 0 := by omega
      simp
    · rw [Nat.digits_def' (b := 10) (by norm_num) h, show (10 * q + d) % 10 = d by omega,
        show (10 * q + d) / 10 = q by omega, List.sum_cons]; omega
  let g (n : ℕ) : ℤ := (A007953 (5 * n) : ℤ) - A007953 n
  have gs (q d : ℕ) (hd : d < 10) : g (10 * q + d) = g q + ((d / 2 : ℕ) : ℤ) + 5 * ((d % 2 : ℕ) : ℤ) - d := by
    have ds5 (q e : ℕ) (he : e ≤ 4) : A007953 (5 * q + e) = A007953 (5 * q) + e := by
      have e1 := ds (5 * q / 10) ((5 * q) % 10 + e) (by omega)
      have e2 := ds (5 * q / 10) ((5 * q) % 10) (by omega)
      rw [show 10 * (5 * q / 10) + ((5 * q) % 10 + e) = 5 * q + e by omega] at e1
      rw [show 10 * (5 * q / 10) + (5 * q) % 10 = 5 * q by omega] at e2; omega
    dsimp only [g]
    rw [show 5 * (10 * q + d) = 10 * (5 * q + d / 2) + 5 * (d % 2) by omega,
      ds _ _ (by omega), ds5 _ _ (by omega), ds _ _ hd]; omega
  have gc : ∀ k j, j < 10 ^ k → g (10 ^ k - 1 - j) = -g j := fun k => by
    induction k with
    | zero =>
      intro j hj
      obtain rfl : j = 0 := by simpa using hj
      simp [g, A007953]
    | succ k ih =>
      intro j hj
      have hP : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
      rw [hP] at hj ⊢
      have s1 := gs (10 ^ k - 1 - j / 10) (9 - j % 10) (by omega)
      have s2 := gs (j / 10) (j % 10) (by omega)
      rw [show 10 * (10 ^ k - 1 - j / 10) + (9 - j % 10) = 10 * 10 ^ k - 1 - j by omega] at s1
      rw [show 10 * (j / 10) + j % 10 = j by omega] at s2
      have := ih (j / 10) (by omega); omega
  have asuc (n : ℕ) : a (n + 1) = a n + Int.sign (g (n + 1)) := Finset.sum_range_succ _ _
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hP : (10 : ℕ) ^ (m + 1) = 2 * (5 * 10 ^ m) := by ring
  have hpos : 0 < 5 * 10 ^ m := by positivity
  rw [show 10 ^ (m + 1) / 2 - 1 = 5 * 10 ^ m - 1 by omega]
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h0 := ih (by omega)
    have s1 := asuc (5 * 10 ^ m - 1 - (i + 1))
    rw [show 5 * 10 ^ m - 1 - (i + 1) + 1 = 5 * 10 ^ m - 1 - i by omega] at s1
    have s2 := asuc (5 * 10 ^ m - 1 + i)
    have hc := gc (m + 1) (5 * 10 ^ m - 1 + i + 1) (by omega)
    rw [show 10 ^ (m + 1) - 1 - (5 * 10 ^ m - 1 + i + 1) = 5 * 10 ^ m - 1 - i by omega] at hc
    rw [hc, Int.sign_neg] at s1
    rw [show 5 * 10 ^ m - 1 + (i + 1) = 5 * 10 ^ m - 1 + i + 1 by omega, s2]; linarith
