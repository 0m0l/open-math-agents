import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2

-- Credit: first proof by @xlh1551; shorter proof by @conormcfarland

open CollatzConjecture

def f (b : ℕ) : ℕ → ℕ → Bool
  | 0, x => x < b
  | k + 1, x => x < b || f b k (collatzStep x)

theorem w (b) : ∀ k x, f b k x → ∃ i, collatzStep^[i] x < b
  | 0, x, e => ⟨0, by simpa [f] using e⟩
  | k + 1, x, e => by
    simp [f] at e
    exact e.elim (⟨0, ·⟩) fun e => let ⟨i, hi⟩ := w b k _ e; ⟨i + 1, hi⟩

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2.H1 := fun n h1 h2 _ => by
  have := (by decide +kernel : ∀ q < 90, ∀ r < 100, f (1000 + 100 * q + r) 132 (1000 + 100 * q + r))
    ((n - 1000) / 100) (by omega) ((n - 1000) % 100) (by omega)
  rw [show 1000 + 100 * ((n - 1000) / 100) + (n - 1000) % 100 = n by omega] at this
  exact w _ _ _ this
