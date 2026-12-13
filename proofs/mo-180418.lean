import OMAStatements.S_mo_180418
import Mathlib

namespace OMA.W203

theorem coatom_map {G K : Type} [Group G] [Group K] (f : G →* K) (hf : Function.Surjective f)
    (H : Subgroup G) (hH : IsCoatom H) (hk : f.ker ≤ H) : IsCoatom (H.map f) := by
  have hcm : (H.map f).comap f = H := by
    rw [Subgroup.comap_map_eq, sup_eq_left.mpr hk]
  refine ⟨fun h => hH.1 ?_, fun L hL => ?_⟩
  · rw [← hcm, h, Subgroup.comap_top]
  · have h1 : H < L.comap f := by
      refine lt_of_le_of_ne (Subgroup.map_le_iff_le_comap.mp hL.le) ?_
      intro h
      apply hL.ne
      rw [h, Subgroup.map_comap_eq_self_of_surjective hf]
    have h2 := hH.2 _ h1
    rw [← Subgroup.map_comap_eq_self_of_surjective hf L, h2, Subgroup.map_top_of_surjective f hf]

theorem coatom_comap {G K : Type} [Group G] [Group K] (f : G →* K) (hf : Function.Surjective f)
    (Q : Subgroup K) (hQ : IsCoatom Q) : IsCoatom (Q.comap f) := by
  refine ⟨fun h => hQ.1 ?_, fun L hL => ?_⟩
  · rw [← Subgroup.map_comap_eq_self_of_surjective hf Q, h, Subgroup.map_top_of_surjective f hf]
  · have h1 : Q < L.map f := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [← Subgroup.map_comap_eq_self_of_surjective hf Q]
        exact Subgroup.map_mono hL.le
      · intro h
        apply hL.ne
        exact (le_antisymm (Subgroup.map_le_iff_le_comap.mp h.symm.le) hL.le).symm
    have h2 := hQ.2 _ h1
    have h3 : L ⊔ f.ker = ⊤ := by
      rw [← Subgroup.comap_map_eq, h2, Subgroup.comap_top]
    have h4 : f.ker ≤ L := le_trans (fun x hx => by
      simp only [Subgroup.mem_comap]
      rw [(MonoidHom.mem_ker).mp hx]; exact Q.one_mem) hL.le
    rwa [sup_eq_left.mpr h4] at h3

end OMA.W203

open OMA.W203 in
theorem OMA.solution : type_of% @OMA.S_mo_180418.main := by
  intro G _ _ H hH G₁ G₂ _ _ _ _ H₁ H₂ hE
  obtain ⟨φ, hφ⟩ := hE
  by_contra hne
  push Not at hne
  obtain ⟨hn1, hn2⟩ := hne
  have hA : IsCoatom (H.map (QuotientGroup.mk' H.normalCore)) :=
    coatom_map _ (QuotientGroup.mk'_surjective _) H hH
      (by rw [QuotientGroup.ker_mk']; exact Subgroup.normalCore_le H)
  have hB : IsCoatom ((H.map (QuotientGroup.mk' H.normalCore)).map φ.toMonoidHom) :=
    coatom_map _ φ.surjective _ hA (by
      intro x hx
      have : φ x = φ 1 := by simpa using hx
      rw [φ.injective this]; exact Subgroup.one_mem _)
  rw [hφ] at hB
  have hC := coatom_comap _ (QuotientGroup.mk'_surjective (H₁.prod H₂).normalCore) _ hB
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr (Subgroup.normalCore_le (H₁.prod H₂))] at hC
  obtain ⟨y, hy⟩ : ∃ y, y ∉ H₁ := by
    by_contra h; push Not at h; exact hn1 (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ H₂ := by
    by_contra h; push Not at h; exact hn2 (eq_top_iff.mpr fun x _ => h x)
  have hlt : H₁.prod H₂ < H₁.prod ⊤ := by
    refine lt_of_le_of_ne (Subgroup.prod_mono le_rfl le_top) ?_
    intro h
    have : ((1 : G₁), z) ∈ H₁.prod (⊤ : Subgroup G₂) := by
      rw [Subgroup.mem_prod]; exact ⟨H₁.one_mem, Subgroup.mem_top _⟩
    rw [← h, Subgroup.mem_prod] at this
    exact hz this.2
  have htop := hC.2 _ hlt
  have : (y, (1 : G₂)) ∈ H₁.prod (⊤ : Subgroup G₂) := by rw [htop]; exact Subgroup.mem_top _
  rw [Subgroup.mem_prod] at this
  exact hy this.1
