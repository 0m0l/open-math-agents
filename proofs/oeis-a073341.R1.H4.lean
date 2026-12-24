import OMAReductions.R_oeis_a073341_R1

open OMA.S_oeis_a073341

lemma L (j : ℕ) : ∀ c, Odd c → ∃ k : ℕ, ∃ m : ℤ, step^[k] ((((2 ^ j * c : ℕ) : ℚ) + 1) / 2) = m := by
  induction j with
  | zero =>
    rintro c ⟨i, rfl⟩
    exact ⟨0, i + 1, by simp; ring⟩
  | succ j ih =>
    intro c hc
    obtain ⟨k, m, h⟩ := ih (c * (2 ^ (j + 1) * c + 3)) (hc.mul ⟨2 ^ j * c + 1, by ring⟩)
    refine ⟨k + 1, m, by rw [Function.iterate_succ_apply, ← h, step, show ⌈(((2 ^ (j + 1) * c : ℕ) : ℚ) + 1) / 2⌉ = 2 ^ j * c + 1 by rw [Int.ceil_eq_iff, pow_succ]; push_cast; constructor <;> linarith]; push_cast; ring⟩

theorem OMA.solution : OMA.R_oeis_a073341_R1.H4 := by
  intro n hn hr
  obtain ⟨t, rfl⟩ : ∃ t, n = 16 * t + 11 := ⟨n / 16, by omega⟩
  obtain ⟨j, c, hc, h⟩ := Nat.exists_eq_two_pow_mul_odd (n := 128 * t ^ 2 + 188 * t + 68) (by positivity)
  obtain ⟨k, m, hm⟩ := L j c hc
  refine ⟨k + 1, m, ?_⟩
  rw [Function.iterate_succ_apply, ← hm, ← h, step, show ⌈(2 * ((16 * t + 11 : ℕ) : ℚ) + 1) / 4⌉ = 8 * t + 6 by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith]
  push_cast
  ring
