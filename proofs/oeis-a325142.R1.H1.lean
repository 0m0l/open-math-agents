import OMAReductions.R_oeis_a325142_R1
import Mathlib

theorem aux : ∀ n ≤ 300, 2 ≤ n → ∃ k ≤ n, (n - k).Prime ∧ (n + k).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a325142_R1.H1 := by
  intro n hn h2
  obtain ⟨k, _, hk⟩ := aux n hn h2
  exact ⟨k, hk⟩
