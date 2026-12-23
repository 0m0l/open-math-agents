import OMAStatements.S_oeis_a285352
open OMA.S_oeis_a285352

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285352.main) := by
  rintro ⟨m, ⟨hm₁, hm₂⟩, _, h⟩
  have H := h 3 (by decide)
  have index := Nat.nth_count (p := fun i => W i = 0) (show W 4 = 0 by decide +kernel)
  change Nat.nth _ 2 = _ at index
  simp [a, index] at H
  grind

