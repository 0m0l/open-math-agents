import OMAReductions.R_oeis_a269740_R1

open OMA.S_oeis_a269740 OMA.R_oeis_a269740_R1

theorem OMA.solution : OMA.R_oeis_a269740_R1.H1 := by
  have rep (d : ℕ) : ∃ m : ℕ, digitSum m = d := by
    induction d with
    | zero => exact ⟨0, by simp [digitSum]⟩
    | succ d ih =>
      obtain ⟨m, hm⟩ := ih
      use 1 + 10 * m
      unfold digitSum at *
      rw [Nat.digits_add 10 (by decide) 1 m (by decide) (.inl (by decide)),
        List.sum_cons, hm, Nat.add_comm]
  intro d hd
  obtain ⟨m, hm⟩ := rep d
  have pos : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this,digitSum] at hm
    omega
  have inc : StrictMono (fun k : ℕ => 10 ^ k * m) := by
    intro i j h
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) h) pos
  apply (Set.infinite_range_of_injective inc.injective).mono
  rintro _ ⟨k, rfl⟩
  refine ⟨Nat.mul_pos (by positivity) pos, ?_⟩
  unfold digitSum at *
  rw [Nat.digits_base_pow_mul (by decide) pos,List.sum_append,hm]
  simp
