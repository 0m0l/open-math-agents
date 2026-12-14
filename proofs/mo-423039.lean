import OMAStatements.S_mo_423039
import Mathlib

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_423039.main := by
  intro O A Q _ _ _ _ _ s t q ht hP hqo hqs horb
  have hs : Continuous s := continuous_fst.comp hP.continuous
  choose C hC hCn using fun x : O => exists_compact_mem_nhds x
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : O => q '' interior (C x))
    (fun x => hqo _ isOpen_interior) (by
      intro z _
      obtain ⟨x, rfl⟩ := hqs z
      exact mem_iUnion.2 ⟨x, mem_image_of_mem q (mem_interior_iff_mem_nhds.2 (hCn x))⟩)
  let K : Set O := ⋃ i ∈ F, C i
  let V : Set O := ⋃ i ∈ F, interior (C i)
  have hK : IsCompact K := F.isCompact_biUnion (fun i _ => hC i)
  have hV : IsOpen V := isOpen_biUnion (fun i _ => isOpen_interior)
  have hVK : V ⊆ K := biUnion_mono subset_rfl (fun i _ => interior_subset)
  refine ⟨K, hK, ?_, ?_⟩
  · exact hP.isCompact_preimage (hK.prod hK)
  · intro x
    have hx := hF (mem_univ (q x))
    simp only [mem_iUnion, mem_image] at hx
    obtain ⟨i, hi, k, hk, hkx⟩ := hx
    obtain ⟨c, hcs, hct⟩ := (horb k x).1 hkx
    obtain ⟨e, hce, hte⟩ := ht c
    have hxt : x ∈ e.target := by rw [← hct, hte]; exact e.map_source hce
    have hsym : e.symm x = c := by rw [← hct, hte]; exact e.left_inv hce
    refine ⟨e.target ∩ e.symm ⁻¹' (s ⁻¹' V),
      e.continuousOn_symm.isOpen_inter_preimage e.open_target (hV.preimage hs), ⟨hxt, ?_⟩, ?_⟩
    · show s (e.symm x) ∈ V
      rw [hsym, hcs]
      exact mem_biUnion hi hk
    refine ⟨fun y => ⟨e.symm y.1, hVK y.2.2⟩, ?_, ?_⟩
    · exact Continuous.subtype_mk
        (e.continuousOn_symm.comp_continuous continuous_subtype_val (fun y => y.2.1)) _
    · intro y
      show t (e.symm y.1) = y.1
      rw [hte]
      exact e.right_inv y.2.1
