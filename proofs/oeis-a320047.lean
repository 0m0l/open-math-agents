import OMAStatements.S_oeis_a320047

open Polynomial OMA.S_oeis_a320047

private lemma Pe (l : ℕ) : P l = C ((l : ℚ) - l * (l + 1) * (2 * l + 1)) + C (3 * (l : ℚ) * (l + 1)) * X := by
  induction l with
  | zero => simp [P]
  | succ l ih =>
    rw [P, Finset.sum_Icc_succ_top (by omega), ← P, ih]
    simp [Finset.sum_range_succ, R, C_ofNat]
    ring

private lemma Ao (k : ℕ) : a (2 * k + 1) = ((k : ℚ) + 1) * (k + 2) * (2 * k + 3) - (k + 1) := by
  simp only [a, U, Pe, coeff_add, coeff_C, coeff_C_mul_X]
  simp [show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.add_mod]; ring

private lemma Ae (k : ℕ) : a (2 * k) = 3 * (k : ℚ) * (k + 1) := by
  simp only [a, U, Pe, coeff_add, coeff_C, coeff_C_mul_X]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a320047.main := by
  have sub := Nat.mul_sub_left_distrib 2
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩ <;> obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · simp [Ae, pow_add, pow_mul]; ring
  · simp [Ao, pow_add, pow_mul]; ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    rw [← sub _ 1, ← sub _ 2,
      ← sub _ 3, ← sub _ 4]
    norm_num [Ae, Nat.add_sub_assoc]
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
    simp (disch := omega) only [Nat.sub_add_comm]
    rw [← sub _ 1, ← sub _ 2,
      ← sub _ 3, ← sub _ 4]
    norm_num [Ao, Nat.add_sub_assoc]
    ring
