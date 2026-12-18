import OMAStatements.S_mo_264064
open LaurentPolynomial
-- All five parts as one term-mode anonymous constructor.
theorem OMA.solution : type_of% @OMA.S_mo_264064.main :=
  ⟨fun K _ e => ⟨eval₂ (Int.castRingHom K) e, by simp⟩,
   fun e => ⟨(eval₂ (algebraMap ℚ ℂ) e).toRatAlgHom, by simp⟩,
   fun K _ p _ hp => ⟨fun f => hp (by simpa using f.injective (by simp : f p = f 0))⟩,
   fun R S _ _ _ _ _ _ U _ _ => ⟨(Algebra.TensorProduct.assoc R S ℂ ℂ S U).symm.trans (Algebra.TensorProduct.congr (Algebra.TensorProduct.rid ..) .refl)⟩,
   fun R _ _ U _ _ q _ h => h ▸ IsScalarTower.algebraMap_apply R ℂ _ q⟩
