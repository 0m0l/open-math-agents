import OMAStatements.S_mo_256288

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.P_mo_256288

private theorem self_torsion (R : CommRingCat.{u}) : Submodule.torsion R R = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff a.prop).mp ha

private theorem etale_counterexample :
    ∃ (X U : Scheme.{0}) (f : U ⟶ X),
      IsIntegral X ∧ Etale f ∧ ¬ IsOpenImmersion f ∧
      ∃ a b : Γ(U, ⊤), a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  let X := Spec (CommRingCat.of ℤ)
  let f : X ⨿ X ⟶ X := coprod.desc (𝟙 X) (𝟙 X)
  have left_comp : (coprod.inl : X ⟶ X ⨿ X) ≫ f = 𝟙 X := coprod.inl_desc _ _
  have right_comp : (coprod.inr : X ⟶ X ⨿ X) ≫ f = 𝟙 X := coprod.inr_desc _ _
  refine ⟨X, X ⨿ X, f, inferInstance, ?_, ?_, ?_⟩
  · let cover := coprodOpenCover.{_, 0} X X
    let (i : cover.I₀) : IsAffine (cover.X i) := by
      cases i <;> exact (inferInstance : IsAffine X)
    refine HasRingHomProperty.of_source_openCover (P := @Etale.{0}) (f := f) cover ?_
    have hid := (HasRingHomProperty.iff_of_isAffine (P := @Etale.{0}) (f := 𝟙 X)).mp
      (inferInstance : Etale (𝟙 X))
    intro i
    cases i with
    | inl i =>
      change RingHom.Etale ((coprod.inl ≫ f).appTop.hom)
      rw [left_comp]
      exact hid
    | inr i =>
      change RingHom.Etale ((coprod.inr ≫ f).appTop.hom)
      rw [right_comp]
      exact hid
  · intro hf
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    apply inl_ne_inr X X x x
    apply f.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply coprod.inl f x, ← Scheme.Hom.comp_apply coprod.inr f x]
    rw [left_comp, right_comp]
  · let e : Γ(X ⨿ X, ⊤) ≅ CommRingCat.of (ℤ × ℤ) :=
      Scheme.Γ.mapIso (asIso (coprodSpec ℤ ℤ)).symm.op ≪≫ Scheme.ΓSpecIso _
    let g := e.symm.commRingCatIsoToRingEquiv
    have hleft : ((1, 0) : ℤ × ℤ) ≠ 0 := by simp
    have hright : ((0, 1) : ℤ × ℤ) ≠ 0 := by simp
    refine ⟨g (1, 0), g (0, 1), ?_, ?_, ?_⟩
    · intro h
      exact hleft (g.injective (h.trans g.map_zero.symm))
    · intro h
      exact hright (g.injective (h.trans g.map_zero.symm))
    · rw [← map_mul]
      have h : ((1, 0) : ℤ × ℤ) * (0, 1) = 0 := by ext <;> simp
      rw [h, map_zero]

end OMA.P_mo_256288

theorem OMA.solution : type_of% @OMA.S_mo_256288.main :=
  ⟨OMA.P_mo_256288.self_torsion, OMA.P_mo_256288.etale_counterexample⟩
