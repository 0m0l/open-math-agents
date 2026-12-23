import OMAStatements.S_mo_479068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479068.main := by
  intro K A M _ _ _ _ _ _ _ _ h
  let f (m : M) : A →ₗ[K] M := (LinearMap.toSpanSingleton A M m).restrictScalars K
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Set.exists_max_image _ id ((Set.finite_Iic (Module.finrank K A)).subset (Set.range_subset_iff.2 fun m => LinearMap.finrank_range_le (f m))) ⟨_, 0, rfl⟩
  have sur : Function.Surjective (f m) := fun x => by
    rcases h (LinearMap.range (LinearMap.toSpanSingleton A M x)) (LinearMap.range (LinearMap.toSpanSingleton A M m)) with hl | hr
    · exact hl ⟨1, one_smul A x⟩
    · by_contra hn
      exact absurd (hm _ ⟨x, rfl⟩) (not_le.2 (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (show LinearMap.range (f m) ≤ LinearMap.range (f x) from hr) fun h' => hn (h' ⟨1, one_smul A x⟩))))
  exact ⟨Module.Finite.of_surjective (f m) sur, LinearMap.finrank_le_finrank_of_surjective sur⟩
