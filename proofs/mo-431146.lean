import OMAStatements.S_mo_431146

theorem OMA.solution : type_of% @OMA.S_mo_431146.main := by
  intro X _ _
  classical
  refine ⟨fun U hU => ?_⟩
  let f : X → Bool := fun x => decide (stoneCechUnit x ∈ U)
  have hf : Continuous f := continuous_of_discreteTopology
  let g : StoneCech X → Bool := stoneCechExtend hf
  have hg_cont : Continuous g := continuous_stoneCechExtend hf
  have hcl : closure U = g ⁻¹' {true} := by
    apply Set.Subset.antisymm
    · have hclosed : IsClosed (g ⁻¹' {true}) :=
        (isClosed_singleton : IsClosed ({true} : Set Bool)).preimage hg_cont
      refine closure_minimal ?_ hclosed
      intro z hz
      have hmem : z ∈ closure (U ∩ Set.range stoneCechUnit) := by
        rw [mem_closure_iff]
        intro W hW hzW
        obtain ⟨y, hyW, hyR⟩ :=
          denseRange_stoneCechUnit.inter_open_nonempty (W ∩ U) (hW.inter hU) ⟨z, hzW, hz⟩
        exact ⟨y, hyW.1, hyW.2, hyR⟩
      have hsub : U ∩ Set.range stoneCechUnit ⊆ g ⁻¹' {true} := by
        rintro y ⟨hyU, x, rfl⟩
        change stoneCechExtend hf (stoneCechUnit x) = true
        have hgx_eq : stoneCechExtend hf (stoneCechUnit x) = f x :=
          congrFun (stoneCechExtend_extends hf) x
        rw [hgx_eq]
        simpa [f] using hyU
      exact closure_minimal hsub hclosed hmem
    · intro z hz
      rw [mem_closure_iff]
      intro W hW hzW
      have hVopen : IsOpen (g ⁻¹' {true}) :=
        (isOpen_discrete ({true} : Set Bool)).preimage hg_cont
      obtain ⟨y, ⟨hyW, hyV⟩, x, rfl⟩ :=
        denseRange_stoneCechUnit.inter_open_nonempty (W ∩ g ⁻¹' {true}) (hW.inter hVopen)
          ⟨z, hzW, hz⟩
      refine ⟨stoneCechUnit x, hyW, ?_⟩
      have hgx : stoneCechExtend hf (stoneCechUnit x) = true := hyV
      have hgx_eq : stoneCechExtend hf (stoneCechUnit x) = f x :=
        congrFun (stoneCechExtend_extends hf) x
      rw [hgx_eq] at hgx
      simpa [f] using hgx
  rw [hcl]
  exact (isOpen_discrete ({true} : Set Bool)).preimage hg_cont
