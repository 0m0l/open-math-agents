import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1
import Mathlib

open CollatzConjecture

/-- `n` reaches `1` within `k` steps. -/
def h : ℕ → ℕ → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || h k (collatzStep n)

theorem w : ∀ k n, h k n → ∃ t, collatzStep^[t] n = 1
  | 0, n, e => ⟨0, by simpa [h] using e⟩
  | k + 1, n, e => by
    simp only [h, Bool.or_eq_true, beq_iff_eq] at e
    exact e.elim (⟨0, ·⟩) fun e => let ⟨t, ht⟩ := w k _ e; ⟨t + 1, ht⟩

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1.H1 := fun n hn hm =>
  w _ _ ((by decide +kernel : ∀ n < 1000, 0 < n → h 178 n) n hm hn)
