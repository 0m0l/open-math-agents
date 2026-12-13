import OMAStatements.S_mo_280569

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_280569.main := by
  intro C _ _ D _ _ A F _ _ G _ _ adj hA
  have hW : (fun _ _ f => A (kernel f) ∧ A (cokernel f) : MorphismProperty C) =
      (MorphismProperty.isomorphisms D).inverseImage F := by
    apply MorphismProperty.ext
    intro X Y f
    change A (kernel f) ∧ A (cokernel f) ↔ IsIso (F.map f)
    rw [hA (kernel f), hA (cokernel f),
      (PreservesKernel.iso F f).isZero_iff, (PreservesCokernel.iso F f).isZero_iff,
      isIso_iff_mono_and_epi (F.map f), Preadditive.mono_iff_isZero_kernel,
      Preadditive.epi_iff_isZero_cokernel]
  rw [hW]
  exact adj.isLocalization
