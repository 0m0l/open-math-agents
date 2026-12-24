import OMAStatements.S_mo_461248

-- The masks 22, 35, 46 work by truncation except at size four, where the middle mask is 5.
theorem OMA.solution : type_of% @OMA.S_mo_461248.main := by
  intro n lo hi
  let signs (mask : ℕ) (i : Fin n) : ℤ := if mask.testBit i.val then 1 else -1
  refine ⟨signs 22, signs (if n = 4 then 5 else 35), signs 46, ?_⟩
  interval_cases n <;> decide +kernel
