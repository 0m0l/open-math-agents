import OMAReductions.R_mo_199606_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_199606

private theorem continuous_projective_linear_equiv {n : ℕ}
    (L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) :
    Continuous (Projectivization.map L.toLinearMap L.injective) := by
  change Continuous (X := Quotient (projectivizationSetoid ℂ (Fin n → ℂ))) _
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  let lift : {v : Fin n → ℂ // v ≠ 0} → {v : Fin n → ℂ // v ≠ 0} :=
    fun v => ⟨L v.1, fun hv => v.2 (L.injective (hv.trans L.map_zero.symm))⟩
  have hlift : Continuous lift :=
    (L.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
  exact isQuotientMap_quotient_mk'.continuous.comp hlift

private theorem projective_image_maps_to {n : ℕ} (A B : Set (Fin n → ℂ))
    (L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (h : Set.MapsTo L A B) :
    Set.MapsTo (Projectivization.map L.toLinearMap L.injective) (projImage A) (projImage B) := by
  rintro _ ⟨v, hvA, hv, rfl⟩
  exact ⟨L v, h hvA, _, Projectivization.map_mk _ _ _ _⟩

theorem OMA.solution : OMA.R_mo_199606_R1.H1 := by
  intro n A B L hAB
  let F := Projectivization.map L.toLinearMap L.injective
  let G := Projectivization.map L.symm.toLinearMap L.symm.injective
  have hGF : Function.LeftInverse G F := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => simp [F, G, Projectivization.map_mk]
  have hFG : Function.RightInverse G F := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => simp [F, G, Projectivization.map_mk]
  let e : Projectivization ℂ (Fin n → ℂ) ≃ₜ Projectivization ℂ (Fin n → ℂ) :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := continuous_projective_linear_equiv L
      continuous_invFun := continuous_projective_linear_equiv L.symm }
  have hL : Set.MapsTo L A B := fun v hv => hAB ▸ Set.mem_image_of_mem L hv
  have hLinv : Set.MapsTo L.symm B A := by
    intro w hw
    rw [← hAB] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    simpa only [L.symm_apply_apply] using hv
  have hF := projective_image_maps_to A B L hL
  have hG := projective_image_maps_to B A L.symm hLinv
  refine ⟨e.subtype (fun p => not_congr ?_)⟩
  change p ∈ projImage A ↔ F p ∈ projImage B
  refine ⟨fun hp => hF hp, fun hp => ?_⟩
  have hp' : G (F p) ∈ projImage A := hG hp
  rwa [hGF p] at hp'
