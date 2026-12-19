import OMAStatements.S_mo_401695

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace OMA.S_mo_401695

private theorem specComp {F L M : Type} [Field F] [Field L] [Field M]
    (i : F →+* L) (j : L →+* M) :
    Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom i) =
      Spec.map (CommRingCat.ofHom (j.comp i)) := by
  rw [← Spec.map_comp]
  rfl

private theorem specCancel {F : Type} [Field F] (σ : F ≃+* F) :
    Spec.map (CommRingCat.ofHom σ.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom σ.toRingHom) = 𝟙 (Spec (CommRingCat.of F)) := by
  rw [specComp]
  have h : σ.symm.toRingHom.comp σ.toRingHom = RingHom.id F :=
    RingHom.ext σ.symm_apply_apply
  rw [h]
  exact Spec.map_id _

private def conjugatePoints {F L : Type} [Field F] [Field L] {C : Scheme}
    (p : C ⟶ Spec (CommRingCat.of F)) (i : F →+* L) (σ : F ≃+* F) :
    Points (conjugate p σ) i ≃ Points p (i.comp σ.toRingHom) where
  toFun x := ⟨x.1, by
    calc
      x.1 ≫ p =
          (x.1 ≫ conjugate p σ) ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
            simp only [conjugate, Category.assoc, specCancel, Category.comp_id]
      _ = _ := by rw [x.2, specComp]⟩
  invFun x := ⟨x.1, by
    have h : (i.comp σ.toRingHom).comp σ.symm.toRingHom = i :=
      RingHom.ext fun a => congrArg i (σ.apply_symm_apply a)
    change x.1 ≫ (p ≫ Spec.map (CommRingCat.ofHom σ.symm.toRingHom)) = _
    rw [← Category.assoc, x.2, specComp, h]⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def extendPoints {F L : Type} [Field F] [Field L] {C : Scheme}
    (p : C ⟶ Spec (CommRingCat.of F)) (i : F →+* L) (σ : F ≃+* F)
    (τ : L ≃+* L) (hτ : ∀ a, τ (i a) = i (σ a)) :
    Points p i ≃ Points (conjugate p σ) i := by
  refine Equiv.trans ?_ (conjugatePoints p i σ).symm
  have h : τ.toRingHom.comp i = i.comp σ.toRingHom := RingHom.ext hτ
  have h' : τ.symm.toRingHom.comp (i.comp σ.toRingHom) = i :=
    RingHom.ext fun a => (τ.symm_apply_eq).2 (hτ a).symm
  refine
    { toFun := fun x => ⟨Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ x.1, ?_⟩
      invFun := fun x => ⟨Spec.map (CommRingCat.ofHom τ.symm.toRingHom) ≫ x.1, ?_⟩
      left_inv := fun x => Subtype.ext ?_
      right_inv := fun x => Subtype.ext ?_ }
  · rw [Category.assoc, x.2, specComp, h]
  · rw [Category.assoc, x.2, specComp, h']
  · simp only [← Category.assoc, specCancel, Category.id_comp]
  · simpa only [← Category.assoc, Category.id_comp, RingEquiv.symm_symm] using
      congrArg (fun f => f ≫ x.1) (specCancel τ.symm)

private theorem sqrtTwoNotRationalSquare : ∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r := by
  intro r hr
  simp only [zero_mul, add_zero] at hr
  have hs : (r : ℝ) ^ 2 = 2 := by exact_mod_cast hr
  have hroot := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hprod : ((r : ℝ) - Real.sqrt 2) * ((r : ℝ) + Real.sqrt 2) = 0 := by
    nlinarith
  rcases mul_eq_zero.mp hprod with he | he
  · exact irrational_sqrt_two ⟨r, sub_eq_zero.mp he⟩
  · exact irrational_sqrt_two ⟨-r, by push_cast; linarith⟩

private theorem realConicCounterexample :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (i : F →+* ℝ)
      (σ : F ≃ₐ[ℚ] F) (a : F),
      a ≠ 0 ∧ ConicHasPoint i a ∧ ¬ ConicHasPoint i (σ a) := by
  let F := QuadraticAlgebra ℚ 2 0
  let : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) := ⟨sqrtTwoNotRationalSquare⟩
  let : Field F := inferInstanceAs (Field (QuadraticAlgebra ℚ 2 0))
  let : NumberField F := NumberField.of_module_finite ℚ F
  let a : F := ⟨0, 1⟩
  let σ : F ≃ₐ[ℚ] F :=
    { __ := starRingAut
      commutes' := fun q => by
        change star (algebraMap ℚ F q) = algebraMap ℚ F q
        ext
        · simp [QuadraticAlgebra.re_star]
        · simp [QuadraticAlgebra.im_star] }
  let s := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hsquare : s * s = (2 : ℚ) • (1 : ℝ) + (0 : ℚ) • s := by
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Algebra.smul_def]
  let i : F →+* ℝ := (QuadraticAlgebra.lift ⟨s, hsquare⟩).toRingHom
  have hi : i a = s := by
    change (0 : ℚ) • (1 : ℝ) + (1 : ℚ) • s = s
    simp
  have hσ : σ a = -a := by
    change star (⟨0, 1⟩ : QuadraticAlgebra ℚ 2 0) = -(⟨0, 1⟩ : QuadraticAlgebra ℚ 2 0)
    ext <;> norm_num [QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  refine ⟨F, inferInstance, inferInstance, i, σ, a, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg i h
    rw [hi, map_zero] at h'
    exact hs.ne' h'
  · refine ⟨Real.sqrt s, 0, 1, Or.inr (Or.inr one_ne_zero), ?_⟩
    simp [hi, Real.sq_sqrt hs.le]
  · rintro ⟨x, y, z, hnonzero, he⟩
    rw [hσ, map_neg, hi] at he
    have hz : z = 0 := by
      by_contra hn
      have hneg : -s * z ^ 2 < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hs) (sq_pos_of_ne_zero hn)
      nlinarith [sq_nonneg x, sq_nonneg y]
    rw [hz] at he
    have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    exact hnonzero.elim (fun h => h hx) (fun h => h.elim (fun h => h hy) (fun h => h hz))

private theorem extendOverFunctionField (F K L : Type) [Field F] [NumberField F]
    [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] [Algebra F L] [Algebra K L]
    [IsScalarTower ℚ F L] [IsScalarTower ℚ K L] [IsDomain (K ⊗[ℚ] F)]
    [IsGalois K L] (σ : F ≃ₐ[ℚ] F) :
    ∃ τ : L ≃+* L, ∀ a, τ (algebraMap F L a) = algebraMap F L (σ a) := by
  let T := K ⊗[ℚ] F
  let : Field T := (Algebra.TensorProduct.isField_of_isAlgebraic ℚ K F
    (Or.inr (NumberField.isAlgebraic F))).toField
  let f := IsScalarTower.toAlgHom ℚ F L
  let e : T →ₐ[K] L := AlgHom.liftEquiv ℚ K F L f
  let g : T →ₐ[K] L := AlgHom.liftEquiv ℚ K F L (f.comp σ.toAlgHom)
  let : Algebra T L := e.toRingHom.toAlgebra
  let : IsScalarTower K T L := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  let φ := g.liftNormal L
  let τ := AlgEquiv.ofBijective φ (AlgHom.normal_bijective K L L φ)
  refine ⟨τ.toRingEquiv, fun a => ?_⟩
  change φ (algebraMap F L a) = algebraMap F L (σ a)
  have h : (algebraMap T L) (1 ⊗ₜ[ℚ] a) = algebraMap F L a := by
    change (1 : K) • algebraMap F L a = _
    exact one_smul _ _
  calc
    φ (algebraMap F L a) = φ ((algebraMap T L) (1 ⊗ₜ[ℚ] a)) := congrArg φ h.symm
    _ = g (1 ⊗ₜ[ℚ] a) := by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
        g.liftNormal_commutes L (1 ⊗ₜ[ℚ] a)
    _ = algebraMap F L (σ a) := by
      change (1 : K) • algebraMap F L (σ a) = _
      exact one_smul _ _

end OMA.S_mo_401695

open OMA.S_mo_401695 in
theorem OMA.solution : type_of% @OMA.S_mo_401695.main := by
  refine ⟨?_, realConicCounterexample, ?_⟩
  · intro F L _ _ _ i σ C p
    exact ⟨⟨conjugatePoints p i σ.toRingEquiv⟩,
      fun τ hτ => ⟨extendPoints p i σ.toRingEquiv τ hτ⟩⟩
  · intro F K L _ _ _ _ _ _ _ _ _ _ _ _ _ σ C p
    obtain ⟨τ, hτ⟩ := extendOverFunctionField F K L σ
    exact ⟨extendPoints p (algebraMap F L) σ.toRingEquiv τ hτ⟩
