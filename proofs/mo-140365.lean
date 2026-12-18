import OMAStatements.S_mo_140365

open OMA.S_mo_140365

theorem OMA.solution : type_of% @OMA.S_mo_140365.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ alg d e
    constructor
    · intro h
      unfold ComonoidLaws at h
      dsimp only at h
      obtain ⟨h1, h2, h3⟩ := h
      letI C : Coalgebra K A :=
        { comul := d.toLinearMap, counit := e.toLinearMap, coassoc := h1,
          rTensor_counit_comp_comul := h2, lTensor_counit_comp_comul := h3 }
      exact ⟨Bialgebra.mk' K A (map_one e) (map_mul e _ _) (map_one d) (map_mul d _ _),
        rfl, HEq.rfl, HEq.rfl⟩
    · rintro ⟨b, hb, hc, hu⟩
      subst hb
      have hc' := eq_of_heq hc
      have hu' := eq_of_heq hu
      have k1 := @Coalgebra.coassoc K A _ _ _ b.toCoalgebra
      have k2 := @Coalgebra.rTensor_counit_comp_comul K A _ _ _ b.toCoalgebra
      have k3 := @Coalgebra.lTensor_counit_comp_comul K A _ _ _ b.toCoalgebra
      unfold ComonoidLaws
      dsimp only
      rw [← hc', ← hu']
      exact ⟨k1, k2, k3⟩
  · intro K A _ _ b
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨HopfAlgebra.antipodeAlgHomOp K A, fun a => ⟨?_, ?_⟩⟩
      · exact HopfAlgebra.mul_antipode_rTensor_comul_apply (R := K) a
      · exact HopfAlgebra.mul_antipode_lTensor_comul_apply (R := K) a
    · rintro ⟨s, hs⟩
      exact ⟨{ toBialgebra := b,
                antipode := (MulOpposite.opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.toLinearMap ∘ₗ
                  s.toLinearMap,
                mul_antipode_rTensor_comul := LinearMap.ext fun a => (hs a).1,
                mul_antipode_lTensor_comul := LinearMap.ext fun a => (hs a).2 }, rfl⟩
