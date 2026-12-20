import OMAStatements.S_mo_269366

open OMA.S_mo_269366

/-! Use the original observation that the bounds force every nonzero vector to be idempotent. -/
theorem OMA.solution : type_of% @OMA.S_mo_269366.main := by
  intro k hk _ h
  let i : Fin k := ⟨0, hk⟩
  let a : NZ k := ⟨fun _ => 1, fun h₀ => by simpa using congrFun h₀ i⟩
  obtain ⟨hl, hu⟩ := h a a
  simp only [min_self, max_self] at hl hu
  have he := le_antisymm hu hl
  simpa [add, a] using congrFun (congrArg Subtype.val he) i
