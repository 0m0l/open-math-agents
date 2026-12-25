import OMAStatements.S_mo_495072

theorem OMA.solution : type_of% @OMA.S_mo_495072.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R M _ _ _
    let act : R →+* Module.End R M := (Algebra.lsmul R R M).toRingHom
    have hker : RingHom.ker act = Module.annihilator R M := by
      ext r
      simp [act, RingHom.mem_ker, Module.mem_annihilator, LinearMap.ext_iff]
    exact ⟨hker, ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivRange act)⟩⟩
  · intro R M N A _ _ _ _ _ _ B hB hml hnr
    have hann : Module.annihilator R M = Module.annihilator R N := by
      ext r
      simp only [Module.mem_annihilator]
      constructor
      · intro hr n
        apply hnr
        intro m
        rw [← hB, hr m, map_zero, AddMonoidHom.zero_apply]
      · intro hr m
        apply hml
        intro n
        rw [hB, hr n, map_zero]
    exact ⟨hann, ⟨Ideal.quotEquivOfEq hann⟩⟩
  · intro M _ p m hx
    rw [Module.mem_annihilator]
    intro x
    rw [natCast_zsmul]
    exact hx x
  · intro d i hi
    omega
