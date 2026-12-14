import OMAReductions.R_mo_218298_R1

-- Step mo-218298.R1.H2: Primitive element of the splitting field of minpoly Q x
-- Credit: @PhantasticUniverse

namespace Mo218298R1H2

open Polynomial

private theorem solve_H2 : OMA.R_mo_218298_R1.H2 := by
  classical
  intro x
  let E := AlgebraicClosure ℚ
  have : Algebra.IsAlgebraic ℚ E := AlgebraicClosure.isAlgebraic ℚ
  have hx_int : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let p : ℚ[X] := minpoly ℚ x
  have hp_ne : p ≠ 0 := minpoly.ne_zero hx_int
  let S : Set E := p.rootSet E
  have hS_fin : S.Finite := Set.toFinite S
  have hxS : x ∈ S := Polynomial.mem_rootSet.mpr ⟨hp_ne, minpoly.aeval ℚ x⟩
  let K : IntermediateField ℚ E := IntermediateField.adjoin ℚ S
  have hK_fin : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun s _ => Algebra.IsIntegral.isIntegral s
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  let a : E := α.val
  have ha_int : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  let g : ℚ[X] := minpoly ℚ a
  have hg_monic : g.Monic := minpoly.monic ha_int
  have hg_irr : Irreducible g := minpoly.irreducible ha_int
  -- Every element of `K` lies in `ℚ(a)`
  have hK_le : K ≤ IntermediateField.adjoin ℚ {a} := by
    intro z hz
    have hmem_top : (⟨z, hz⟩ : K) ∈ IntermediateField.adjoin ℚ ({α} : Set K) := by
      rw [hα]; trivial
    obtain ⟨f, h, hfh⟩ := (IntermediateField.mem_adjoin_simple_iff ℚ (⟨z, hz⟩ : K)).mp hmem_top
    refine (IntermediateField.mem_adjoin_simple_iff ℚ z).mpr ⟨f, h, ?_⟩
    have hval := congrArg K.val hfh
    rw [map_div₀, ← Polynomial.aeval_algHom_apply K.val α f,
      ← Polynomial.aeval_algHom_apply K.val α h] at hval
    exact hval
  refine ⟨g, hg_monic, hg_irr, fun y hy => ?_⟩
  have hy_int : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
  -- Build the `ℚ`-algebra isomorphism `ℚ(a) ≃ₐ[ℚ] ℚ(y)` sending `a ↦ y`
  let pbA := IntermediateField.adjoin.powerBasis ha_int
  let pbY := IntermediateField.adjoin.powerBasis hy_int
  have hpb_min : minpoly ℚ pbA.gen = minpoly ℚ pbY.gen := by
    have h1 : minpoly ℚ pbA.gen = g := by
      refine (minpoly.eq_of_irreducible_of_monic hg_irr ?_ hg_monic).symm
      apply (IntermediateField.adjoin ℚ {a}).val.injective
      rw [map_zero]
      have h := Polynomial.aeval_algHom_apply (IntermediateField.adjoin ℚ {a}).val pbA.gen g
      exact h.symm.trans (minpoly.aeval ℚ a)
    have h2 : minpoly ℚ pbY.gen = g := by
      refine (minpoly.eq_of_irreducible_of_monic hg_irr ?_ hg_monic).symm
      apply (IntermediateField.adjoin ℚ {y}).val.injective
      rw [map_zero]
      have h := Polynomial.aeval_algHom_apply (IntermediateField.adjoin ℚ {y}).val pbY.gen g
      exact h.symm.trans hy
    rw [h1, h2]
  let e : IntermediateField.adjoin ℚ {a} ≃ₐ[ℚ] IntermediateField.adjoin ℚ {y} :=
    pbA.equivOfMinpoly pbY hpb_min
  -- Extend `e` (composed with inclusion `ℚ(y) →ₐ[ℚ] E`) to an embedding `τ : E →ₐ[ℚ] E`
  let φ : IntermediateField.adjoin ℚ {a} →ₐ[ℚ] E :=
    (IntermediateField.adjoin ℚ {y}).val.comp e.toAlgHom
  -- `φ` maps `S ⊆ ℚ(a)` injectively into `S`, hence surjectively onto `S`!
  let Sfin : Finset E := hS_fin.toFinset
  have hS_sub : ∀ s ∈ Sfin, s ∈ IntermediateField.adjoin ℚ {a} := fun s hs =>
    hK_le (IntermediateField.subset_adjoin ℚ S (hS_fin.mem_toFinset.mp hs))
  let mapS (s : E) (hs : s ∈ Sfin) : E := φ ⟨s, hS_sub s hs⟩
  have hmaps : ∀ s (hs : s ∈ Sfin), mapS s hs ∈ Sfin := by
    intro s hs
    rw [hS_fin.mem_toFinset]
    refine Polynomial.mem_rootSet.mpr ⟨hp_ne, ?_⟩
    have hs0 : aeval s p = 0 := (Polynomial.mem_rootSet.mp (hS_fin.mem_toFinset.mp hs)).2
    have hsub0 : aeval (⟨s, hS_sub s hs⟩ : IntermediateField.adjoin ℚ {a}) p = 0 := by
      apply (IntermediateField.adjoin ℚ {a}).val.injective
      rw [map_zero]
      have h := Polynomial.aeval_algHom_apply (IntermediateField.adjoin ℚ {a}).val
        (⟨s, hS_sub s hs⟩ : IntermediateField.adjoin ℚ {a}) p
      exact h.symm.trans hs0
    dsimp only [mapS]
    rw [Polynomial.aeval_algHom_apply, hsub0, map_zero]
  have hinj : ∀ s₁ s₂ (h₁ : s₁ ∈ Sfin) (h₂ : s₂ ∈ Sfin), mapS s₁ h₁ = mapS s₂ h₂ → s₁ = s₂ := by
    intro s₁ s₂ h₁ h₂ hEq
    exact congrArg Subtype.val (φ.injective hEq)
  obtain ⟨s, hs, hs_eq⟩ := Finset.surj_on_of_inj_on_of_card_le mapS hmaps hinj le_rfl x
    (hS_fin.mem_toFinset.mpr hxS)
  rw [hs_eq]
  exact (e ⟨s, hS_sub s hs⟩).2

end Mo218298R1H2

theorem OMA.solution : OMA.R_mo_218298_R1.H2 :=
  Mo218298R1H2.solve_H2
