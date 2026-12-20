import FormalConjectures.OEIS.«238281»

/-! Finite-case disproof using the previously reported witness n = 14. -/
-- Original formalization: @rleshner; witness: OEIS Open.

theorem OMA.disproof : ¬ (type_of% @OeisA238281.conjecture_2) := by
  intro h
  obtain ⟨k, hk, hlt, hp, he⟩ := h 14 (by decide) (by decide)
  interval_cases k <;> revert hp he <;> decide +kernel
