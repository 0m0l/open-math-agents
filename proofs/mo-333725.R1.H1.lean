import OMAReductions.R_mo_333725_R1

-- Step mo-333725.R1.H1: hypothesis H1 of reduction mo-333725.R1
-- Credit: @Stewasev
-- H1 := ∀ (Y : Type) [TopologicalSpace Y] [TopologicalSpace.MetrizableSpace Y] [CompactSpace Y]
--     [ConnectedSpace Y] [Nontrivial Y], Indecomposable Y →
--     @MeasurableSet (Y × Y) (borel (Y × Y)) {p | p.2 ∈ composant p.1}

open Set Topology TopologicalSpace MeasureTheory OMA.S_mo_333725

theorem OMA.solution : OMA.R_mo_333725_R1.H1 := by
  intro Y _ _ _ _ _ _
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  let _ : MeasurableSpace (Y × Y) := borel (Y × Y)
  have _ : BorelSpace (Y × Y) := ⟨rfl⟩
  obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis Y
  let b' : Set (Set Y) := {U ∈ b | U.Nonempty}
  have hb'_count : b'.Countable := hb_count.mono (fun _ h ↦ h.1)
  have hEq : {p : Y × Y | p.2 ∈ composant p.1} =
      ⋃ U ∈ b', {p : Y × Y | p.2 ∈ connectedComponentIn Uᶜ p.1} := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hy
      obtain ⟨K, ⟨⟨hKc, hKconn⟩, hKne, hxK⟩, hyK⟩ := mem_sUnion.mp hy
      have hKopen : IsOpen Kᶜ := hKc.isClosed.isOpen_compl
      have hKcomp_ne : Kᶜ.Nonempty := by
        rwa [nonempty_compl]
      obtain ⟨z, hz⟩ := hKcomp_ne
      obtain ⟨U, hUb, hzU, hUK⟩ := hb_basis.isOpen_iff.mp hKopen z hz
      refine ⟨U, ⟨hUb, ⟨z, hzU⟩⟩, ?_⟩
      have hKUc : K ⊆ Uᶜ := subset_compl_comm.mp hUK
      exact hKconn.isPreconnected.subset_connectedComponentIn hxK hKUc hyK
    · rintro ⟨U, ⟨hUb, hUne⟩, hy⟩
      have hUopen : IsOpen U := hb_basis.isOpen hUb
      let F : Set Y := Uᶜ
      have hFc : IsClosed F := hUopen.isClosed_compl
      have hx : x ∈ F := connectedComponentIn_nonempty_iff.mp ⟨y, hy⟩
      let K : Set Y := connectedComponentIn F x
      have hKclosed : IsClosed K := by
        have hcomp : IsClosed (connectedComponent (⟨x, hx⟩ : F)) := isClosed_connectedComponent
        have hEqK : K = ((↑) : F → Y) '' connectedComponent (⟨x, hx⟩ : F) :=
          connectedComponentIn_eq_image hx
        rw [hEqK]
        let _ : CompactSpace F := isCompact_iff_compactSpace.mp hFc.isCompact
        exact (hcomp.isCompact.image continuous_subtype_val).isClosed
      have hKcompact : IsCompact K := hKclosed.isCompact
      have hKconn : IsConnected K := ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
      have hKne : K ≠ univ := by
        intro hEqU
        obtain ⟨z, hzU⟩ := hUne
        have hzK : z ∈ K := by rw [hEqU]; trivial
        exact connectedComponentIn_subset F x hzK hzU
      exact mem_sUnion.mpr ⟨K, ⟨⟨hKcompact, hKconn⟩, hKne, mem_connectedComponentIn hx⟩, hy⟩
  rw [hEq]
  refine MeasurableSet.biUnion hb'_count fun U hU ↦ ?_
  have hClosed : IsClosed {p : Y × Y | p.2 ∈ connectedComponentIn Uᶜ p.1} :=
    OMA.R_mo_333725_R1.RelativeComponents.closed_relative_component_graph
      (hb_basis.isOpen hU.1).isClosed_compl
  exact hClosed.measurableSet
