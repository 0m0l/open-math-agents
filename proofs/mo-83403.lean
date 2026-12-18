import OMAStatements.S_mo_83403
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DedekindDomain.Basic

theorem OMA.solution : type_of% @OMA.S_mo_83403.main := by
  have hiff : ∀ (R M : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [AddCommGroup M] [Module R M],
      Module.Flat R M ↔ Module.IsTorsionFree R M := by
    intro R M _ _ _ _ _
    constructor
    · intro hflat
      exact Module.Flat.isTorsionFree
    · intro htf
      infer_instance
  refine ⟨hiff, ?_⟩
  intro R S _ _ _ _ _ _ hinj
  rw [hiff]
  exact Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
