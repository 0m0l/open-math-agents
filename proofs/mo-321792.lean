import OMAStatements.S_mo_321792
import Mathlib.RingTheory.Localization.FractionRing

theorem OMA.solution : type_of% @OMA.S_mo_321792.main := by
  intro R _ _
  refine ⟨IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R),
    IsFractionRing.ringEquivOfRingEquivHom_injective R (FractionRing R), fun σ => ⟨?_, ?_⟩⟩
  · intro r
    simpa [IsFractionRing.ringEquivOfRingEquivHom_apply] using
      IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing R) (L := FractionRing R) σ r
  · intro τ hτ
    ext x
    have hEq : (τ : FractionRing R →+* FractionRing R) =
        ((IsFractionRing.ringEquivOfRingEquivHom R (FractionRing R) σ :
          FractionRing R ≃+* FractionRing R) :
          FractionRing R →+* FractionRing R) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors R)
      ext r
      simp [hτ r, IsFractionRing.ringEquivOfRingEquivHom_apply,
        IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    exact congrArg (fun f => f x) hEq
