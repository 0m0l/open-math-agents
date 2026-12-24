import OMAReductions.R_OeisA104320_conjecture_R2_H2_R1

open OeisA104320

private def hasZero : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, x => decide (0 < x) && (decide (x%3 = 0) || hasZero k (x/3))

private theorem hasZero_sound (k x : ℕ) (h : hasZero k x = true) : 0 ∈ Nat.digits 3 x := by
  induction k generalizing x with
  | zero => cases h
  | succ k ih =>
    simp only [hasZero, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    rw [Nat.digits_def' (by decide) h.1, List.mem_cons]
    exact h.2.imp Eq.symm (ih _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem table : ∀ i : Fin 150, hasZero 32 (2 ^ (17 + 2*i.val)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA104320_conjecture_R2_H2_R1.H1 := by
  intro n hl hu ho
  obtain ⟨i,hi⟩ := ho
  have h := table ⟨i-8, by omega⟩
  change hasZero 32 (2 ^ (17 + 2*(i-8))) = true at h
  rw [show 17 + 2*(i-8) = n by omega] at h
  exact List.count_pos_iff.mpr (hasZero_sound _ _ h)
