import OMAStatements.S_mo_321792

open OMA.S_mo_321792

theorem OMA.solution : type_of% @OMA.S_mo_321792.main := by
  intro R _ _
  refine ⟨IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R),
    IsFractionRing.ringEquivOfRingEquivHom_injective R (FractionRing R), ?_⟩
  intro σ
  have hσ : ∀ r : R,
      IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R) σ
        (algebraMap R (FractionRing R) r) = algebraMap R (FractionRing R) (σ r) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap σ
  refine ⟨hσ, ?_⟩
  intro τ hτ
  apply RingEquiv.toRingHom_injective
  exact IsFractionRing.ringHom_ext (fun r => (hτ r).trans (hσ r).symm)
