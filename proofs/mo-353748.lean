import OMAStatements.S_mo_353748

open OMA.S_mo_353748

theorem OMA.solution : type_of% @OMA.S_mo_353748.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      refine ⟨(x - y) / 2, y, Prod.ext ?_ rfl⟩
      show 2 * ((x - y) / 2) + y = x
      omega
    · rintro ⟨a, b, h⟩
      simp only [angles, Prod.mk.injEq] at h
      omega
  · simp [angles]
  · simp [angles]
  · intro x y
    refine ⟨y + 2 * x, -x, ?_, ?_⟩
    · simp only [Prod.mk.injEq]
      omega
    · intro i j h
      simp only [Prod.mk.injEq] at h ⊢
      omega
  · intro A B U V ra rb sa sb ca cb h1 h2 h3 h4 h
    obtain ⟨a, b, hab⟩ := h true
    have e1 := h1 a
    have e2 := h2 b
    rw [h3] at e1
    rw [h4] at e2
    revert hab e1 e2
    cases ra a <;> cases rb b <;> decide
