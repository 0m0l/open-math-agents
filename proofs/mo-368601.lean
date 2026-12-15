import OMAStatements.S_mo_368601
import Mathlib

theorem noiso368601 (c : ℕ → Bool) : ¬ IsOpen ({c} : Set (ℕ → Bool)) := by
  intro hc
  let s : ℕ → (ℕ → Bool) := fun n => Function.update c n (!c n)
  have ht : Filter.Tendsto s Filter.atTop (nhds c) := by
    rw [tendsto_pi_nhds]
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_gt_atTop k] with n hn
    simp only [s]
    rw [Function.update_of_ne (ne_of_lt hn)]
  obtain ⟨n, hn⟩ := (ht.eventually (hc.mem_nhds rfl)).exists
  have h2 := congrFun (Set.mem_singleton_iff.mp hn) n
  simp [s] at h2

theorem OMA.solution : type_of% @OMA.S_mo_368601.main := by
  refine ⟨fun x => ⟨Set.univ, isOpen_univ, Set.mem_univ _, ⟨Homeomorph.Set.univ _⟩⟩, ?_⟩
  intro X _ _ hX
  refine ⟨fun x V hV hxV => ?_, fun x hx => ?_⟩
  · obtain ⟨U, hU, hxU, ⟨h⟩⟩ := hX x
    let W : Set (ℕ → Bool) := h.symm ⁻¹' {u : U | (u : X) ∈ V}
    have hW : IsOpen W := (hV.preimage continuous_subtype_val).preimage h.symm.continuous
    have hxW : h ⟨x, hxU⟩ ∈ W := by
      simp only [W, Set.mem_preimage, Homeomorph.symm_apply_apply, Set.mem_setOf_eq]
      exact hxV
    obtain ⟨C, hC, hxC, hCW⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open hxW hW
    refine ⟨Subtype.val '' (h ⁻¹' C), ⟨⟨x, hxU⟩, hxC, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      have := hCW hu
      simpa [W] using this
    · exact hU.isOpenMap_subtype_val _ ((hC.isOpen).preimage h.continuous)
    · exact (h.isCompact_preimage.mpr hC.isClosed.isCompact).image continuous_subtype_val
  · obtain ⟨U, hU, hxU, ⟨h⟩⟩ := hX x
    have h1 : IsOpen ((Subtype.val : U → X) ⁻¹' {x}) := hx.preimage continuous_subtype_val
    have h2 : (Subtype.val : U → X) ⁻¹' {x} = {⟨x, hxU⟩} := by
      ext u; simp [Subtype.ext_iff]
    rw [h2] at h1
    have h3 := h.isOpenMap _ h1
    rw [Set.image_singleton] at h3
    exact noiso368601 _ h3
