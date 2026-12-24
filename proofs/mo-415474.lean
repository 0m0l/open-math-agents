import OMAStatements.S_mo_415474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415474.main := by
  intro K U V W _ _ _ _ _ _ _ _ _ _ f g hf hg hd
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 := LinearMap.finrank_range_le g
  rw [LinearMap.range_eq_top.mpr hg, finrank_top] at h2
  have e1 : Module.finrank K U = Module.finrank K V := by omega
  have e2 : Module.finrank K U = Module.finrank K W := by omega
  exact ⟨⟨hf, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e1).mp hf⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank e2).mpr hg, hg⟩⟩
