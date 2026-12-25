import OMAStatements.S_mo_144540

/-!
Source: https://mathoverflow.net/questions/144540
Credit: @Kay0k1

Explicit singleton basis for uniformly separated metric spaces. The entire basis is locally finite with the same witnessing radius, without selecting covers. Not a ZF independence result.
-/

open OMA.S_mo_144540

theorem OMA.solution : type_of% @OMA.S_mo_144540.main := by
  intro X inst r hr sep
  have B (x : X) : Metric.ball x r = {x} := by
    ext y
    change dist y x < r ↔ y = x
    exact ⟨fun h => Classical.byContradiction fun ne => (sep y x ne).not_gt h, fun h => by simp [h, hr]⟩
  refine ⟨B, ?_, ?_⟩
  · intro U _ x hx
    exact ⟨x, by simp [B], by simpa [B] using hx⟩
  · intro x
    apply (Set.finite_singleton x).subset
    rintro y ⟨z,hx,hy⟩
    simp only [B, Set.mem_singleton_iff] at hx hy
    exact hy.symm.trans hx
