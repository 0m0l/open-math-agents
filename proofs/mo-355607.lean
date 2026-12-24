import OMAStatements.S_mo_355607
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_355607.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y f r s _ hs
    constructor
    · rintro rfl; exact hs
    · rintro ⟨⟨y0, hy0⟩, h2⟩
      obtain ⟨⟨y1, hy1⟩, h3⟩ := hs
      obtain ⟨x, hx⟩ := h3 y0
      obtain ⟨x', hx'⟩ := h2 y1
      have a1 := hy0 x
      have a2 := hy1 x'
      simp only [Function.swap] at hx hy1 a2
      linarith
  · intro X Y f e r hsym ⟨⟨x0, hx0⟩, h⟩
    refine ⟨⟨e x0, fun x => ?_⟩, fun y => ?_⟩
    · simp only [Function.swap]
      rw [hsym, Equiv.symm_apply_apply]; exact hx0 (e x)
    · obtain ⟨y', hy'⟩ := h (e.symm y)
      refine ⟨e.symm y', ?_⟩
      simp only [Function.swap]
      rw [hsym, Equiv.apply_symm_apply]; exact hy'
  · refine ⟨fun p => Real.sin p.1, Real.contDiff_sin.comp contDiff_fst, ⟨⟨-(Real.pi / 2), fun y => ?_⟩, fun x => ⟨0, Real.neg_one_le_sin x⟩⟩,
      ⟨⟨0, fun x => Real.sin_le_one x⟩, fun y => ⟨Real.pi / 2, ?_⟩⟩⟩
    · simp [Real.sin_neg]
    · simp
