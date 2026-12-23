import OMAStatements.S_mo_126549

-- Credit: @science-prince
-- The wedge gives inclusion of the two interval preimages almost everywhere.
-- This proves the stated bound only, not decay uniformly over Y as ε tends to zero.
theorem OMA.solution : type_of% @OMA.S_mo_126549.main := by
  intro Ω _ P _ X Y f g _ _ _ _ x y b a e hb _ _ h
  rw [← x _ measurableSet_Icc, ← y _ measurableSet_Icc]
  exact MeasureTheory.measure_mono_ae (h.mono fun _ r t ↦
    ⟨(div_le_iff₀' (by linarith)).2 (t.1.trans r.2.2), r.2.1.trans t.2⟩)
