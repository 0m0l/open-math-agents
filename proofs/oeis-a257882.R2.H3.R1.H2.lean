import OMAReductions.R_oeis_a257882_R2_H3_R1

-- Credit: @pankajarm. Short rises cannot undo a large fall.
-- Shorter proof by KoaOkano.

theorem OMA.solution : OMA.R_oeis_a257882_R2_H3_R1.H2 := by
  intro f K M hM hK i j hij hlen moves bad
  have bound (t : ℕ) (ht : i ≤ t) (htj : t ≤ j) :
      f t ≤ f i + ((t : ℤ) - i) * M ∧
      (f i ≤ f t ∨ f t + K ≤ f i + ((t : ℤ) - i) * M) := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      obtain ⟨hu,hd⟩ := ih (by omega)
      have grow : f i + (((t+1 : ℕ) : ℤ) - i) * M = f i + ((t : ℤ) - i) * M + M := by
        push_cast
        ring
      rw [grow]
      rcases moves t ht htj with h|h
      · exact ⟨by nlinarith,Or.inr (by omega)⟩
      · exact ⟨by omega,by omega⟩
  rcases (bound j hij le_rfl).2 with h|h
  · omega
  · nlinarith [mul_le_mul_of_nonneg_right hlen hM.le]
