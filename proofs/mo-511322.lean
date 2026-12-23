import OMAStatements.S_mo_511322

open OMA.S_mo_511322

theorem OMA.solution : type_of% @OMA.S_mo_511322.main := by
  intro M Riem _ _ _ _ _ D hdense
  have hopen : IsOpen (Subtype.val ⁻¹' D.U : Set D.Riemc) :=
    D.U_open.preimage continuous_subtype_val
  have hne : (Subtype.val ⁻¹' D.U : Set D.Riemc).Nonempty :=
    ⟨⟨D.g0, D.g0_mem_Riemc⟩, D.g0_mem_U⟩
  obtain ⟨⟨g', hg'c⟩, hg'U, hg'disc⟩ :=
    hdense.inter_open_nonempty (Subtype.val ⁻¹' D.U : Set D.Riemc) hopen hne
  haveI : DiscreteTopology (D.crit g') := hg'disc
  obtain ⟨φ, hφ⟩ := D.transport g' hg'U
  apply D.S_nondiscrete
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have hψ : Continuous (fun y : D.S => (⟨φ y.1, hφ ⟨y.1, y.2, rfl⟩⟩ : D.crit g')) :=
    Continuous.subtype_mk (φ.continuous.comp continuous_subtype_val) _
  have hpre := (isOpen_discrete ({⟨φ x.1, hφ ⟨x.1, x.2, rfl⟩⟩} : Set (D.crit g'))).preimage hψ
  have hset : (fun y : D.S => (⟨φ y.1, hφ ⟨y.1, y.2, rfl⟩⟩ : D.crit g')) ⁻¹'
      {⟨φ x.1, hφ ⟨x.1, x.2, rfl⟩⟩} = {x} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro h
      have hxy : y.1 = x.1 := φ.injective h
      exact Subtype.ext hxy
    · intro h
      rw [h]
  rw [← hset]
  exact hpre
