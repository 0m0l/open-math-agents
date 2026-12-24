import OMAStatements.S_mo_195892

open OMA.S_mo_195892 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_195892.main := by
  classical
  intro Ω _ _ μ _ _ V hV
  refine ⟨fun v => ({(v : Ω)} : Set Ω).indicator 1, V.indicator 1,
    fun _ => measurable_const.indicator (measurableSet_singleton _),
    fun v x => by by_cases h : x = (v : Ω) <;> simp [indicator, h],
    fun v => by rw [integral_indicator (measurableSet_singleton (v : Ω))]; simp,
    fun x => ⟨by
      rintro _ ⟨v, rfl⟩
      by_cases hx : x ∈ V <;> by_cases hv : x = v <;> simp_all [indicator],
    fun b hb => by
      by_cases hx : x ∈ V
      · simpa [indicator, hx] using hb ⟨⟨x, hx⟩, rfl⟩
      · obtain ⟨x0, hx0⟩ := nonempty_iff_ne_empty.mpr (show V ≠ ∅ from fun h => hV (h ▸ .empty))
        simpa [indicator, hx, show x ≠ x0 from fun e => hx (e ▸ hx0)] using hb ⟨⟨x0, hx0⟩, rfl⟩⟩,
    fun hm => hV (by
      convert hm (measurableSet_singleton 1)
      ext x; by_cases hx : x ∈ V <;> simp [indicator, hx]),
    by convert hV; ext x; by_cases hx : x ∈ V <;> simp [indicator, hx]⟩
