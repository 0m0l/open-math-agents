import OMAStatements.S_mo_513186

open OMA.S_mo_513186

theorem OMA.solution : type_of% @OMA.S_mo_513186.main := by
  have hTest (n : Nat) : emptyAfterInvertingTwo (test n) := by
    refine ⟨n + 1, ?_⟩
    simp [test]
  refine ⟨hTest, ?_⟩
  intro Center Chart inside eq hCover hEmpty hUnique hFactor
  obtain ⟨p, _⟩ := hFactor 0 (hTest 0)
  obtain ⟨i, hi⟩ := hCover p
  obtain ⟨k, hk⟩ := hEmpty i
  obtain ⟨q, hq⟩ := hFactor k (hTest k)
  have hiq : inside i q := hUnique p q ▸ hi
  have hBad := hq i hiq _ _ hk
  have hPos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hLt : 2 ^ k < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  simp only [test, Nat.mul_one, Nat.mul_zero, Nat.mod_eq_of_lt hLt, Nat.zero_mod] at hBad
  exact (Nat.ne_of_gt hPos) hBad
