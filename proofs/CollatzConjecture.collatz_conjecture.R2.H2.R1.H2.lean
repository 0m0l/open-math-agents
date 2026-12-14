import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1

open CollatzConjecture

private def h : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || h k (collatzStep n)

private theorem w : ∀ k n, h k n → ∃ t, collatzStep^[t] n = 1
  | 0, n, e => ⟨0, by simpa [h] using e⟩
  | k + 1, n, e => by
    simp only [h, Bool.or_eq_true, beq_iff_eq] at e
    exact e.elim (⟨0, ·⟩) fun e => let ⟨t, ht⟩ := w k _ e; ⟨t + 1, ht⟩

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1.H2 := fun n _ h2 _ _ => by
  have := (by decide +kernel : ∀ q < 100, 9 < q → ∀ r < 100, h 262 (100 * q + r)) (n / 100) (by omega) (by omega) (n % 100) (by omega)
  rw [Nat.div_add_mod] at this
  exact w _ _ this
