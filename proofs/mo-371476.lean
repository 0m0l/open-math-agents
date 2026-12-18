import OMAStatements.S_mo_371476
open OMA.S_mo_371476 Complex

-- C = 1: on each patch the Hilbert multiplier is the constant -I or I, which has norm one.
theorem OMA.solution : type_of% @OMA.S_mo_371476.main := fun χ _ => ⟨1, one_pos, fun a M h =>
  ⟨by simpa [H] using (norm_nonneg _).trans h.1, fun s j x => by
  have e : block χ (H a) s j x = (if s then -I else I) * block χ a s j x := by
    rw [block, block, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have : 0 < m := by simp at hm; omega
    cases s <;> simp [H, this, this.asymm] <;> ring
  cases s <;> simpa [e] using h.2 _ j x⟩⟩
