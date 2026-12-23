import OMAStatements.S_mo_211770

open scoped unitInterval

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211770.main) := by
  intro h
  letI : TopologicalSpace (ULift ℤ) := ⊤
  letI : ContinuousVAdd ℤ (ULift ℤ) := ⟨continuous_top⟩
  obtain ⟨L, -, hl⟩ := h ℤ (ULift ℤ) (fun x y => ⟨y.down - x.down, ULift.ext _ _ (sub_add_cancel _ _)⟩)
    (fun g k e => by simpa using congrArg ULift.down (e ⟨0⟩)) ⟨0⟩ Unit 0 ⟨fun z => ⟨⌊(z.2 : ℝ)⌋⟩, continuous_top⟩
    fun _ => ULift.ext _ _ (by simp)
  have := PreconnectedSpace.constant inferInstance (L.continuous.comp (continuous_const.prodMk continuous_id : Continuous fun t : I => ((), t))) (x := 0) (y := 1)
  have h0 := congrArg ULift.down (hl () 0)
  have h1 := congrArg ULift.down (hl () 1)
  simp at h0 h1 this
  omega
