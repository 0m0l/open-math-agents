import OMAStatements.S_mo_357758

open OMA.S_mo_357758


set_option synthInstance.maxSize 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_357758.main := by
  refine ⟨fun a b => (((a.val+2)*(b.val+2) + if a.val / 3 = b.val / 3 then 99 else 0 : ℕ) : ℝ), ?_⟩
  simp only [Removed, Wins, ne_eq, ← Nat.cast_add, Nat.cast_lt, Nat.cast_inj]
  decide +kernel
