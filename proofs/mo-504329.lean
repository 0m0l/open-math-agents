import OMAStatements.S_mo_504329

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_504329.main := by
  intro A D _ _ _ _ Q R adj P hP _ _ S hS
  let _ : R.IsRightAdjoint := ⟨Q, ⟨adj⟩⟩
  let _ : Mono S.f := hS.mono_f
  let _ : Epi S.g := hS.epi_g
  refine ShortComplex.ShortExact.mk' (hS.exact.map_of_mono_of_preservesKernel R
    inferInstance inferInstance) ?_ ?_
  · change Mono (R.map S.f)
    infer_instance
  · change Epi (R.map S.g)
    constructor
    intro Z f g heq
    apply hP.def f g
    intro test
    obtain ⟨lift, hlift⟩ := Projective.factors ((adj.homEquiv P S.X₃).symm test) S.g
    have htest : (adj.homEquiv P S.X₂) lift ≫ R.map S.g = test := by
      rw [← adj.homEquiv_naturality_right, hlift, Equiv.apply_symm_apply]
    rw [← htest, Category.assoc, Category.assoc, heq]
