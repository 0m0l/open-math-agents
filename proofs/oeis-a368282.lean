import OMAStatements.S_oeis_a368282

open OMA.S_oeis_a368282 Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a368282.main := fun d hd w h => by
  have nx (i : ℕ) : offset w d (i + 1) = offset w d i + (d + (w i).toNat) := by
    unfold offset; rw [ones, Nat.mul_succ]; omega
  have rn (i j : ℕ) (hj : j ≤ d) : ones w (offset w d i + j) = ones w (offset w d i) + j := by
    induction j with
    | zero => simp
    | succ j ih => rw [← Nat.add_assoc, ones, h.1 i j (by omega), ih (by omega)]; rfl
  have of (i : ℕ) : ones w (offset w d i) = d * i := by
    induction i with
    | zero => simp [offset, ones]
    | succ i ih =>
      rw [nx]; cases hi : w i with
      | false => change ones w (offset w d i + (d + 0)) = _; rw [Nat.add_zero, rn i d le_rfl, ih, Nat.mul_succ]
      | true => change ones w (offset w d i + (d + 1)) = _; rw [← Nat.add_assoc, ones, h.2 i hi, rn i d le_rfl, ih, Nat.mul_succ]; rfl
  have bi (k : ℕ) : ∃ i j : ℕ, k = offset w d i + j ∧ j < d + (w i).toNat := by
    induction k with
    | zero => exact ⟨0, 0, by simp [offset, ones], by omega⟩
    | succ k ih =>
      obtain ⟨i, j, rfl, hj⟩ := ih
      by_cases hb : j + 1 < d + (w i).toNat
      · exact ⟨i, j + 1, by omega, hb⟩
      · exact ⟨i + 1, 0, by rw [nx]; omega, by omega⟩
  refine ⟨rfl, fun k => ?_⟩
  obtain ⟨i, j, rfl, hj⟩ := bi k
  by_cases ht : j < d
  · have hb := rn i j (by omega); have hb' := rn i (j + 1) (by omega)
    rw [of] at hb hb'
    rw [hb, mul_add_div hd, div_eq_of_lt ht, show offset w d i + j + 1 = offset w d i + (j + 1) by omega, hb']
    simp [offset]; omega
  · have hw : w i = true := by cases he : w i <;> simp_all <;> omega
    have : j = d := by simp [hw] at hj; omega
    subst j
    have hb := rn i d le_rfl; rw [of] at hb
    rw [ones, h.2 i hw, hb, mul_add_div hd, Nat.div_self hd, show ones w (i + 1) = ones w i + 1 by rw [ones, hw]; rfl]
    simp [offset]; omega
