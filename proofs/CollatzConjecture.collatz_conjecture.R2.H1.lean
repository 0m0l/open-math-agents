import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2

/-! Finite base case using Mathlib's orbit list and membership theorem.
This replaces the bespoke Boolean checker and its soundness proof. -/
open CollatzConjecture

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2.H1 := by
  have h : ∀ n : Fin 999, 1 ∈ List.iterate collatzStep (n.val + 1) 179 := by
    decide +kernel
  intro n hn hlt
  obtain ⟨t, _, ht⟩ := List.mem_iterate.mp (h ⟨n - 1, by omega⟩)
  exact ⟨t, by simpa [Nat.sub_add_cancel hn] using ht.symm⟩
