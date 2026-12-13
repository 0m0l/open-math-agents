import OMAStatements.S_mo_126549

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_126549.main := by
  intro Ω m P hp X Y fX fY _ _ _ _ lawX lawY β a ε hβ _ _ bounds
  rw [← lawY _ measurableSet_Icc, ← lawX _ measurableSet_Icc]
  apply measure_mono_ae
  filter_upwards [bounds] with ω h hy
  exact ⟨(div_le_iff₀ (zero_lt_one.trans hβ)).2
    (by simpa [mul_comm] using hy.1.trans h.2.2), h.2.1.trans hy.2⟩
