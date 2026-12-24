import OMAStatements.S_oeis_a289411

open OMA.S_oeis_a289411 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289411.main := by
  have ds (n : ℕ) : A007953 n = n % 10 + A007953 (n / 10) := by
    unfold A007953
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · rw [Nat.digits_def' (b := 10) (by decide) h, List.sum_cons]
  let g (n : ℕ) : ℤ := (A007953 (5 * n) : ℤ) - A007953 n
  have gs (n : ℕ) : g n = g (n/10) + ↑(n%10/2) + 5 * ↑(n%2) - ↑(n%10) := by
    dsimp only [g]
    rw [ds (5*n), ds n, ds (5*n/10), ds (5*(n/10)),
      show 5*n/10/10 = 5*(n/10)/10 by omega]
    omega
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
      rw [gs (10 * 10^k - 1 - j), gs j,
        show (10 * 10^k - 1 - j)/10 = 10^k - 1 - j/10 by omega, ih _ (by omega)]
      omega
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
