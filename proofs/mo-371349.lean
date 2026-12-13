import OMAStatements.S_mo_371349

-- setPush is Set.kernImage: closedness is isClosedMap_iff_kernImage and the reciprocity law is
-- Set.kernImage_preimage_union; Spec ℚ to Spec ℤ is not closed since (0) is not maximal in ℤ.
theorem OMA.solution : type_of% @OMA.S_mo_371349.main := by
  refine ⟨fun _ _ f => ⟨fun hc V U hv hu =>
    have h := isClosedMap_iff_kernImage.1 hc hu
    (congrArg interior Set.kernImage_preimage_union).trans ((hv.union h).interior_eq.trans (congrArg (V ∪ ·) h.interior_eq.symm)),
    isClosedMap_iff_kernImage.trans (and_iff_left fun _ _ => Set.kernImage_preimage_union).symm⟩,
    fun _ _ _ _ _ => ?_, ?_, fun hc => by
    simpa [PrimeSpectrum.isClosed_singleton_iff_isMaximal, Ideal.comap_bot_of_injective _ (Int.castRingHom ℚ).injective_int, ← Ring.isField_iff_maximal_bot, Int.not_isField] using hc {⊥} isClosed_singleton⟩ <;>
  exact fun _ _ _ _ _ _ _ _ => ⟨TensorProduct.AlgebraTensorModule.cancelBaseChange .., fun _ _ _ => rfl⟩
