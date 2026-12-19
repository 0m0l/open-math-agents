import OMAReductions.R_oeis_a179295_R1
-- Step oeis-a179295.R1.H1: hypothesis H1 of reduction oeis-a179295.R1
-- Credit: @muhuuh

/-!
A finite check: every prime `p ≤ 400` has a prime `q < 30` with `p + q + 1` prime,
found by a kernel-checked search.
-/

theorem OMA.solution : OMA.R_oeis_a179295_R1.H1 := by
  have h : ∀ p < 401, p.Prime → ∃ q < 30, q.Prime ∧ (p + q + 1).Prime := by
    decide +kernel
  intro p hp hpr
  obtain ⟨q, -, h⟩ := h p (by omega) hpr
  exact ⟨q, h⟩
