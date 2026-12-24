import OMAStatements.S_mo_61015

open OMA.S_mo_61015 AlgebraicGeometry CategoryTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_61015.main) := by
  intro h
  let D : CoarseData ℚ :=
    { F := Spec (.of ℚ)
      M := Spec (.of (Polynomial ℚ))
      π := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom 0))
      fF := 𝟙 _
      fM := Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))) }
  have hp : IsProper D.fM := h ℚ D
    (by dsimp [D]; infer_instance)
    (by dsimp [D]; infer_instance)
    (by dsimp [D]; infer_instance)
  have hf : IsFinite D.fM :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hp, by dsimp [D]; infer_instance⟩
  have hm : (algebraMap ℚ (Polynomial ℚ)).Finite :=
    (IsFinite.SpecMap_iff _).mp hf
  exact Polynomial.not_finite (RingHom.finite_algebraMap.mp hm)
