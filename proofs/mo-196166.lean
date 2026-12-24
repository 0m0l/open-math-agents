import OMAStatements.S_mo_196166
import Mathlib.Topology.LocalAtTarget

theorem OMA.solution : type_of% @OMA.S_mo_196166.main := by
  intro X ι _ U hU hcover
  let V : ι × ι → Set (X × X) := fun p => U p.1 ×ˢ U p.2
  have hopen : ∀ p, IsOpen (V p) := fun p => (hU p.1).prod (hU p.2)
  have hall : (⋃ p, V p) = Set.univ := by
    have mem (x : X) : ∃ i, x ∈ U i :=
      Set.mem_iUnion.mp (hcover.symm ▸ Set.mem_univ x : x ∈ ⋃ i, U i)
    apply Set.eq_univ_of_forall
    rintro ⟨x, y⟩
    obtain ⟨i, hi⟩ := mem x
    obtain ⟨j, hj⟩ := mem y
    exact Set.mem_iUnion.mpr ⟨(i, j), hi, hj⟩
  have hV := TopologicalSpace.IsOpenCover.of_sets hopen hall
  rw [hV.isClosed_iff_coe_preimage]
  exact ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩
