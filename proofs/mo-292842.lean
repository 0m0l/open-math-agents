import OMAStatements.S_mo_292842

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_292842.main := by
  rintro G _ _ _ _ _ N S IsLevi hP₀ hM₀ _ _ hSM _ _ hn hcomp ⟨L, hL, _, hML⟩ hconj hcentral
  refine ⟨L, ⟨hL, hML⟩, ?_⟩
  intro K hK
  obtain ⟨u, hu, hKL⟩ := hconj K L hK.1 hL
  have huc : u ∈ centralizer (S : Set G) := by
    rw [mem_centralizer_iff]
    intro s hs
    have hsM := hSM hs
    have hcommL : (u * s * u⁻¹) * s⁻¹ ∈ L := mul_mem ((hKL s).mp (hK.2 hsM)) (inv_mem (hML hsM))
    have hcommN : (u * s * u⁻¹) * s⁻¹ ∈ N := by
      simpa only [mul_assoc] using mul_mem hu (hn s (hP₀ (hM₀ hsM)) _ (inv_mem hu))
    have he := disjoint_def.mp (hcomp L hL).2.1 hcommL hcommN
    calc
      s * u = (((u * s * u⁻¹) * s⁻¹)⁻¹ * u) * s := by group
      _ = u * s := by simp [he]
  have he : u = 1 := disjoint_def.mp hcentral hu huc
  ext x
  simpa [he] using hKL x
