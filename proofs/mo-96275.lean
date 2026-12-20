import OMAStatements.S_mo_96275
import Mathlib
open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hAB r hr hmin
  have hAi : ∀ y, A (i y) = i (B y) := fun y => LinearMap.congr_fun hAB y
  constructor
  · rintro ⟨_, h2⟩ s x _ hx0 hx
    exact h2 s ⟨x, hx0, hx⟩
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy0, hy⟩ := hr
      refine ⟨i y, fun h0 => hy0 (hi (by rw [h0, map_zero])), ?_⟩
      rw [hAi, hy, map_smul]
    · rintro s ⟨x, hx0, hx⟩
      set K := LinearMap.range i with hK
      have hsup : x ∈ K ⊔ Kᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hsup
      have hAK : ∀ z ∈ K, A z ∈ K := by
        rintro _ ⟨y, rfl⟩
        exact ⟨B y, (hAi y).symm⟩
      have hAKo : ∀ z ∈ Kᗮ, A z ∈ Kᗮ := by
        intro z hz
        rw [Submodule.mem_orthogonal]
        intro v hv
        rw [← hA v z]
        exact (Submodule.mem_orthogonal _ _).1 hz _ (hAK v hv)
      have hd : A u - s • u = s • w - A w := by
        rw [map_add, smul_add] at hx
        linear_combination (norm := module) hx
      have hmem1 : A u - s • u ∈ K := K.sub_mem (hAK u hu) (K.smul_mem s hu)
      have hmem2 : A u - s • u ∈ Kᗮ := by
        rw [hd]; exact Kᗮ.sub_mem (Kᗮ.smul_mem s hw) (hAKo w hw)
      have hz : A u - s • u = 0 := by
        have := Submodule.inf_orthogonal_eq_bot K
        have hmem : A u - s • u ∈ K ⊓ Kᗮ := ⟨hmem1, hmem2⟩
        rw [this] at hmem
        exact hmem
      have hu' : A u = s • u := sub_eq_zero.1 hz
      have hw' : A w = s • w := by
        rw [hz] at hd
        exact (sub_eq_zero.1 hd.symm).symm
      by_cases hw0 : w = 0
      · subst hw0
        have hu0 : u ≠ 0 := by simpa using hx0
        obtain ⟨y, rfl⟩ := hu
        apply hmin s
        refine ⟨y, fun h0 => hu0 (by rw [h0, map_zero]), ?_⟩
        apply hi
        rw [← hAi, hu', map_smul]
      · exact h s w hw hw0 hw'
