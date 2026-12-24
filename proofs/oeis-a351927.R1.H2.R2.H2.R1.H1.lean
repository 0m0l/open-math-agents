import OMAReductions.R_oeis_a351927_R1_H2_R2_H2_R1

-- Credit: @vavo

private def hasZero : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, v => decide (v ≠ 0) && (decide (v % 3 = 0) || hasZero k (v/3))

private theorem sound (k v : ℕ) (h : hasZero k v = true) : 0 ∈ Nat.digits 3 v := by
  induction k generalizing v with
  | zero => simp [hasZero] at h
  | succ k ih =>
    simp only [hasZero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) h.1, List.mem_cons]
    exact h.2.imp Eq.symm (ih _)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 300).all (fun i =>
    hasZero 15 (2^(2001+i))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a351927_R1_H2_R2_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 300 ∧ n = 2001+i :=
    ⟨n-2001, by omega, by omega⟩
  exact sound 15 _ (List.all_eq_true.mp checked i (List.mem_range.mpr hi'))
