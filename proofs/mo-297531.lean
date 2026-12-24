import OMAStatements.S_mo_297531

open OMA.S_mo_297531

namespace OMA.P_mo_297531

open AlgebraicGeometry CategoryTheory Polynomial MO297531 ProjectiveInvariant
open scoped TensorProduct

section LocallyOfFiniteType

lemma locallyOfFiniteType_affineOver (f : Polynomial Quad) :
    LocallyOfFiniteType (affineOver f).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing f))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change RingHom.FiniteType (algebraMap Quad (Localization.Away f))
  rw [RingHom.finiteType_algebraMap]
  exact Algebra.FiniteType.trans (R := Quad) (S := Polynomial Quad) (A := Localization.Away f)
    inferInstance inferInstance

end LocallyOfFiniteType

section GeometricallyIntegral

noncomputable def localizationTensorEquiv {K : Type} [Field K] [Algebra Quad K]
    (f : Polynomial Quad) :
    (Localization.Away f ⊗[Quad] K) ≃+* Localization.Away (f.map (algebraMap Quad K)) := by
  let φ : Quad →+* K := algebraMap Quad K
  let g : Polynomial K := f.map φ
  let toLocK : Polynomial Quad →+* Localization.Away g :=
    (algebraMap (Polynomial K) (Localization.Away g)).comp (Polynomial.mapRingHom φ)
  have hunit1 : IsUnit (toLocK f) := by
    change IsUnit (algebraMap (Polynomial K) (Localization.Away g) g)
    exact IsLocalization.Away.algebraMap_isUnit g
  let lift1 : Localization.Away f →+* Localization.Away g :=
    IsLocalization.Away.lift f hunit1
  have hlift1_alg : ∀ a : Quad, lift1 (algebraMap Quad (Localization.Away f) a) =
      algebraMap K (Localization.Away g) (φ a) := by
    intro a
    change lift1 (algebraMap (Polynomial Quad) (Localization.Away f) (C a)) = _
    rw [IsLocalization.Away.lift_eq]
    simp [toLocK, φ]
    rfl
  let alg1 : Localization.Away f →ₐ[Quad] Localization.Away g :=
    { toRingHom := lift1
      commutes' := fun a => hlift1_alg a }
  let alg2 : K →ₐ[Quad] Localization.Away g :=
    IsScalarTower.toAlgHom Quad K (Localization.Away g)
  let fwd : (Localization.Away f ⊗[Quad] K) →+* Localization.Away g :=
    (Algebra.TensorProduct.lift alg1 alg2 (fun _ _ => Commute.all _ _)).toRingHom
  let polyToTens : Polynomial K →+* (Localization.Away f ⊗[Quad] K) :=
    Polynomial.eval₂RingHom
      (Algebra.TensorProduct.includeRight (R := Quad) (A := Localization.Away f) (B := K)).toRingHom
      (algebraMap (Polynomial Quad) (Localization.Away f) X ⊗ₜ[Quad] (1 : K))
  have hpolyToTens_map : ∀ p : Polynomial Quad,
      polyToTens (p.map φ) = algebraMap (Polynomial Quad) (Localization.Away f) p ⊗ₜ[Quad] (1 : K) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add, map_add, hp, hq, TensorProduct.add_tmul]
    | monomial n a =>
      simp only [Polynomial.map_monomial, polyToTens, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_monomial]
      change (1 ⊗ₜ[Quad] φ a) * (algebraMap (Polynomial Quad) (Localization.Away f) X ⊗ₜ[Quad] (1 : K)) ^ n = _
      have hpow : (algebraMap (Polynomial Quad) (Localization.Away f) X ⊗ₜ[Quad] (1 : K)) ^ n =
          algebraMap (Polynomial Quad) (Localization.Away f) (X ^ n) ⊗ₜ[Quad] (1 : K) := by
        induction n with
        | zero => simp [Algebra.TensorProduct.one_def]
        | succ k hk =>
          rw [pow_succ, pow_succ, hk, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_mul]
      rw [hpow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [show φ a = a • (1 : K) by rw [Algebra.smul_def, mul_one],
        ← TensorProduct.smul_tmul, Algebra.smul_def]
      congr 1
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul]
      rfl
  have hunit2 : IsUnit (polyToTens g) := by
    rw [hpolyToTens_map f]
    have hu : IsUnit (algebraMap (Polynomial Quad) (Localization.Away f) f) :=
      IsLocalization.Away.algebraMap_isUnit f
    exact hu.map (Algebra.TensorProduct.includeLeftRingHom (R := Quad) (A := Localization.Away f) (B := K))
  let bwd : Localization.Away g →+* (Localization.Away f ⊗[Quad] K) :=
    IsLocalization.Away.lift g hunit2
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers g)
    apply Polynomial.ringHom_ext'
    · ext k
      simp only [RingHom.comp_apply, RingHom.id_apply, bwd, fwd, IsLocalization.Away.lift_eq,
        polyToTens, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change (Algebra.TensorProduct.lift alg1 alg2 (fun _ _ => Commute.all _ _)) (1 ⊗ₜ[Quad] k) = _
      simp [alg2]
      rfl
    · simp only [RingHom.comp_apply, RingHom.id_apply, bwd, fwd, IsLocalization.Away.lift_eq,
        polyToTens, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change (Algebra.TensorProduct.lift alg1 alg2 (fun _ _ => Commute.all _ _))
        (algebraMap (Polynomial Quad) (Localization.Away f) X ⊗ₜ[Quad] (1 : K)) = _
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      change IsLocalization.Away.lift f hunit1 (algebraMap (Polynomial Quad) (Localization.Away f) X) = _
      rw [IsLocalization.Away.lift_eq]
      simp [toLocK]
      rfl
  · apply RingHom.ext
    intro t
    have hcomp : bwd.comp lift1 =
        (Algebra.TensorProduct.includeLeftRingHom (R := Quad) (A := Localization.Away f) (B := K)) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      apply Polynomial.ringHom_ext'
      · ext a
        simp only [RingHom.comp_apply, lift1, IsLocalization.Away.lift_eq, toLocK,
          Polynomial.coe_mapRingHom, Polynomial.map_C, bwd, polyToTens,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        change (1 : Localization.Away f) ⊗ₜ[Quad] φ a =
          algebraMap (Polynomial Quad) (Localization.Away f) (C a) ⊗ₜ[Quad] (1 : K)
        rw [show φ a = a • (1 : K) by rw [Algebra.smul_def, mul_one],
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
      · simp only [RingHom.comp_apply, lift1, IsLocalization.Away.lift_eq, toLocK,
          Polynomial.coe_mapRingHom, Polynomial.map_X, bwd, polyToTens,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        rfl
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have h1 : bwd (fwd (x ⊗ₜ[Quad] 1)) = x ⊗ₜ[Quad] 1 := by
        have hx := RingHom.congr_fun hcomp x
        simpa [fwd, alg1] using hx
      have h2 : bwd (fwd (1 ⊗ₜ[Quad] y)) = 1 ⊗ₜ[Quad] y := by
        simp only [fwd, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.lift_tmul, map_one, one_mul, alg2]
        change bwd (algebraMap (Polynomial K) (Localization.Away g) (C y)) = _
        simp [bwd, polyToTens]
      have hmul : (x ⊗ₜ[Quad] y) = (x ⊗ₜ[Quad] (1 : K)) * ((1 : Localization.Away f) ⊗ₜ[Quad] y) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [hmul, map_mul, map_mul, h1, h2]
    | add t1 t2 ht1 ht2 =>
      simp only [RingHom.comp_apply, RingHom.id_apply, map_add] at ht1 ht2 ⊢
      rw [ht1, ht2]

lemma geometricallyIntegral_affineOver {f : Polynomial Quad} (hf : f.Monic) :
    GeometricallyIntegral (affineOver f).hom := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  let φ : CommRingCat.of Quad ⟶ CommRingCat.of K := (Scheme.Spec.preimage y).unop
  have hy : Spec.map φ = y := Scheme.Spec.map_preimage y
  letI : Algebra Quad K := φ.hom.toAlgebra
  have hpb : IsPullback fst snd (affineOver f).hom (Spec.map φ) := hy.symm ▸ h
  let e1 : Z ≅ Limits.pullback (affineOver f).hom (Spec.map φ) := hpb.isoPullback
  let e2 : Limits.pullback (affineOver f).hom (Spec.map φ) ≅
      Spec (.of (Localization.Away f ⊗[Quad] K)) :=
    pullbackSpecIso Quad (Localization.Away f) K
  let e : Z ≅ Spec (.of (Localization.Away f ⊗[Quad] K)) := e1 ≪≫ e2
  have hg_ne : f.map (algebraMap Quad K) ≠ 0 := (hf.map (algebraMap Quad K)).ne_zero
  have hle : Submonoid.powers (f.map (algebraMap Quad K)) ≤ nonZeroDivisors (Polynomial K) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hg_ne)
  haveI : IsDomain (Localization.Away (f.map (algebraMap Quad K))) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  haveI : IsDomain (Localization.Away f ⊗[Quad] K) :=
    (localizationTensorEquiv f).toMulEquiv.isDomain (Localization.Away (f.map (algebraMap Quad K)))
  haveI : IsIntegral (Spec (.of (Localization.Away f ⊗[Quad] K))) := inferInstance
  exact IsIntegral.of_isIso e.inv

end GeometricallyIntegral

section NonIsomorphic

noncomputable def quadToReal : Quad →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 2, by
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num⟩

lemma quadToReal_d : quadToReal d = Real.sqrt 2 := by
  change (0 : ℚ) • (1 : ℝ) + (1 : ℚ) • Real.sqrt 2 = Real.sqrt 2
  simp

noncomputable def realBaseChange {f g : Polynomial Quad}
    (φ : affineRing f →ₐ[Quad] affineRing g) :
    Localization.Away (f.map quadToReal.toRingHom) →ₐ[ℝ]
      Localization.Away (g.map quadToReal.toRingHom) := by
  let fR : Polynomial ℝ := f.map quadToReal.toRingHom
  let gR : Polynomial ℝ := g.map quadToReal.toRingHom
  let toR : Polynomial Quad →+* Localization.Away gR :=
    (algebraMap (Polynomial ℝ) (Localization.Away gR)).comp (Polynomial.mapRingHom quadToReal.toRingHom)
  have hunit_g : IsUnit (toR g) := by
    change IsUnit (algebraMap (Polynomial ℝ) (Localization.Away gR) gR)
    exact IsLocalization.Away.algebraMap_isUnit gR
  let mapG : affineRing g →+* Localization.Away gR :=
    IsLocalization.Away.lift g hunit_g
  let xImg : Localization.Away gR :=
    mapG (φ (algebraMap (Polynomial Quad) (affineRing f) X))
  let polyHom : Polynomial ℝ →ₐ[ℝ] Localization.Away gR :=
    Polynomial.aeval xImg
  have hpoly_map : ∀ p : Polynomial Quad,
      polyHom (p.map quadToReal.toRingHom) = mapG (φ (algebraMap (Polynomial Quad) (affineRing f) p)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add, map_add, hp, hq]
    | monomial n a =>
      simp only [Polynomial.map_monomial, polyHom, Polynomial.aeval_monomial, map_pow]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
      congr 1
      have hφa : φ (algebraMap (Polynomial Quad) (affineRing f) (C a)) =
          algebraMap Quad (affineRing g) a := by
        exact φ.commutes a
      rw [hφa]
      change algebraMap ℝ (Localization.Away gR) (quadToReal a) =
        mapG (algebraMap (Polynomial Quad) (affineRing g) (C a))
      rw [IsLocalization.Away.lift_eq]
      simp only [toR, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      rfl
  have hunit_f : IsUnit (polyHom fR) := by
    rw [hpoly_map f]
    have hu : IsUnit (algebraMap (Polynomial Quad) (affineRing f) f) :=
      IsLocalization.Away.algebraMap_isUnit f
    exact (hu.map φ.toRingHom).map mapG
  let ringHom : Localization.Away fR →+* Localization.Away gR :=
    IsLocalization.Away.lift fR hunit_f
  exact
    { toRingHom := ringHom
      commutes' := fun r => by
        change ringHom (algebraMap (Polynomial ℝ) (Localization.Away fR) (C r)) = _
        rw [IsLocalization.Away.lift_eq]
        exact Polynomial.aeval_C xImg r }

lemma realBaseChange_X {f g : Polynomial Quad} (φ : affineRing f →ₐ[Quad] affineRing g)
    (hunit_g : IsUnit (((algebraMap (Polynomial ℝ) (Localization.Away (g.map quadToReal.toRingHom))).comp
      (Polynomial.mapRingHom quadToReal.toRingHom)) g)) :
    realBaseChange φ (algebraMap (Polynomial ℝ) (Localization.Away (f.map quadToReal.toRingHom)) X) =
      IsLocalization.Away.lift g hunit_g (φ (algebraMap (Polynomial Quad) (affineRing f) X)) := by
  unfold realBaseChange
  dsimp only [AlgHom.coe_mk, RingHom.coe_coe]
  rw [IsLocalization.Away.lift_eq]
  exact Polynomial.aeval_X _

lemma realBaseChange_comp_id {f g : Polynomial Quad}
    (φ : affineRing f ≃ₐ[Quad] affineRing g) :
    ∀ x, realBaseChange φ.symm.toAlgHom (realBaseChange φ.toAlgHom x) = x := by
  let fR := f.map quadToReal.toRingHom
  let gR := g.map quadToReal.toRingHom
  have h : (realBaseChange φ.symm.toAlgHom).toRingHom.comp (realBaseChange φ.toAlgHom).toRingHom =
      RingHom.id (Localization.Away fR) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers fR)
    apply Polynomial.ringHom_ext'
    · ext r
      change realBaseChange φ.symm.toAlgHom (realBaseChange φ.toAlgHom (algebraMap ℝ _ r)) =
        algebraMap ℝ _ r
      rw [AlgHom.commutes, AlgHom.commutes]
    · change realBaseChange φ.symm.toAlgHom
          (realBaseChange φ.toAlgHom (algebraMap (Polynomial ℝ) (Localization.Away fR) X)) =
        algebraMap (Polynomial ℝ) (Localization.Away fR) X
      let toG : Polynomial Quad →+* Localization.Away gR :=
        (algebraMap (Polynomial ℝ) (Localization.Away gR)).comp (Polynomial.mapRingHom quadToReal.toRingHom)
      have hunit_g : IsUnit (toG g) := by
        change IsUnit (algebraMap (Polynomial ℝ) (Localization.Away gR) gR)
        exact IsLocalization.Away.algebraMap_isUnit gR
      let mapG : affineRing g →+* Localization.Away gR :=
        IsLocalization.Away.lift g hunit_g
      let toF : Polynomial Quad →+* Localization.Away fR :=
        (algebraMap (Polynomial ℝ) (Localization.Away fR)).comp (Polynomial.mapRingHom quadToReal.toRingHom)
      have hunit_f : IsUnit (toF f) := by
        change IsUnit (algebraMap (Polynomial ℝ) (Localization.Away fR) fR)
        exact IsLocalization.Away.algebraMap_isUnit fR
      let mapF : affineRing f →+* Localization.Away fR :=
        IsLocalization.Away.lift f hunit_f
      have h1 : realBaseChange φ.toAlgHom (algebraMap (Polynomial ℝ) (Localization.Away fR) X) =
          mapG (φ (algebraMap (Polynomial Quad) (affineRing f) X)) :=
        realBaseChange_X φ.toAlgHom hunit_g
      have h2 : (realBaseChange φ.symm.toAlgHom).toRingHom.comp mapG =
          mapF.comp φ.symm.toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers g)
        apply Polynomial.ringHom_ext'
        · ext a
          simp only [RingHom.comp_apply, mapG, IsLocalization.Away.lift_eq, toG,
            Polynomial.coe_mapRingHom, Polynomial.map_C]
          have hφa : φ.symm (algebraMap (Polynomial Quad) (affineRing g) (C a)) =
              algebraMap (Polynomial Quad) (affineRing f) (C a) :=
            φ.symm.commutes a
          change realBaseChange φ.symm.toAlgHom (algebraMap (Polynomial ℝ) (Localization.Away gR) (C (quadToReal a))) =
            mapF (φ.symm (algebraMap (Polynomial Quad) (affineRing g) (C a)))
          rw [hφa]
          change realBaseChange φ.symm.toAlgHom (algebraMap ℝ _ (quadToReal a)) =
            mapF (algebraMap (Polynomial Quad) (affineRing f) (C a))
          rw [AlgHom.commutes]
          change algebraMap ℝ (Localization.Away fR) (quadToReal a) =
            IsLocalization.Away.lift f hunit_f (algebraMap (Polynomial Quad) (affineRing f) (C a))
          rw [IsLocalization.Away.lift_eq]
          simp only [toF, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          rfl
        · simp only [RingHom.comp_apply, mapG, IsLocalization.Away.lift_eq, toG,
            Polynomial.coe_mapRingHom, Polynomial.map_X]
          exact realBaseChange_X φ.symm.toAlgHom hunit_f
      rw [h1]
      have h2' : realBaseChange φ.symm.toAlgHom (mapG (φ (algebraMap (Polynomial Quad) (affineRing f) X))) =
          mapF (algebraMap (Polynomial Quad) (affineRing f) X) := by
        have h := RingHom.congr_fun h2 (φ (algebraMap (Polynomial Quad) (affineRing f) X))
        change realBaseChange φ.symm.toAlgHom (mapG (φ (algebraMap (Polynomial Quad) (affineRing f) X))) =
          mapF (φ.symm (φ (algebraMap (Polynomial Quad) (affineRing f) X))) at h
        rwa [AlgEquiv.symm_apply_apply] at h
      rw [h2']
      change IsLocalization.Away.lift f hunit_f (algebraMap (Polynomial Quad) (affineRing f) X) = _
      rw [IsLocalization.Away.lift_eq]
      simp only [toF, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
  intro x
  exact RingHom.congr_fun h x

lemma irreducible_X_sq_add_sqrt_two :
    Irreducible (X ^ 2 + C (Real.sqrt 2) : Polynomial ℝ) := by
  have hdeg : (X ^ 2 + C (Real.sqrt 2) : Polynomial ℝ).natDegree = 2 := by
    compute_degree!
  have hnotunit : ¬ IsUnit (X ^ 2 + C (Real.sqrt 2) : Polynomial ℝ) := by
    intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine ⟨hnotunit, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hab
    have h0 : (0 : Polynomial ℝ).natDegree = 2 := hab ▸ hdeg
    simp at h0
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hab
    have h0 : (0 : Polynomial ℝ).natDegree = 2 := hab ▸ hdeg
    simp at h0
  have hdeg_add : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_cases ha : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree ha0 ▸ by simp [ha])
  · by_cases hb : b.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (Polynomial.degree_eq_natDegree hb0 ▸ by simp [hb])
    · exfalso
      have ha1 : a.natDegree = 1 := by omega
      have hroot : ∃ r : ℝ, a.eval r = 0 := by
        use -a.coeff 0 / a.coeff 1
        have haeq := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq ha1)
        have hc1 : a.coeff 1 ≠ 0 := by
          rw [← ha1]
          exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        conv_lhs => rw [haeq]
        simp [hc1]
        field_simp
        ring
      obtain ⟨r, hr⟩ := hroot
      have hval : (X ^ 2 + C (Real.sqrt 2) : Polynomial ℝ).eval r = 0 := by
        rw [hab, Polynomial.eval_mul, hr, zero_mul]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at hval
      have hsq : 0 ≤ r ^ 2 := sq_nonneg r
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith

lemma unit_of_localization_away_irreducible {g : Polynomial ℝ} (hg : Irreducible g)
    (w : (Localization.Away g)ˣ) :
    ∃ (c : ℝ) (k : ℤ), c ≠ 0 ∧
      (w : Localization.Away g) =
        algebraMap ℝ (Localization.Away g) c *
          ((IsLocalization.Away.algebraMap_isUnit g).unit ^ k : (Localization.Away g)ˣ) := by
  have hg_ne : g ≠ 0 := hg.ne_zero
  have hle : Submonoid.powers g ≤ nonZeroDivisors (Polynomial ℝ) := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hg_ne)
  have hinj : Function.Injective (algebraMap (Polynomial ℝ) (Localization.Away g)) :=
    IsLocalization.injective (Localization.Away g) hle
  obtain ⟨⟨p, ⟨_, a, rfl⟩⟩, hp⟩ := IsLocalization.surj (Submonoid.powers g) (w : Localization.Away g)
  obtain ⟨⟨q, ⟨_, b, rfl⟩⟩, hq⟩ := IsLocalization.surj (Submonoid.powers g) ((w⁻¹ : (Localization.Away g)ˣ) : Localization.Away g)
  dsimp only at hp hq
  have hpq : p * q = g ^ (a + b) := by
    apply hinj
    rw [map_mul, ← hp, ← hq]
    calc
      (w : Localization.Away g) * algebraMap (Polynomial ℝ) (Localization.Away g) (g ^ a) *
          ((w⁻¹ : (Localization.Away g)ˣ) * algebraMap (Polynomial ℝ) (Localization.Away g) (g ^ b))
        = ((w : Localization.Away g) * (w⁻¹ : (Localization.Away g)ˣ)) *
          (algebraMap (Polynomial ℝ) (Localization.Away g) (g ^ a) *
            algebraMap (Polynomial ℝ) (Localization.Away g) (g ^ b)) := by ring
      _ = algebraMap (Polynomial ℝ) (Localization.Away g) (g ^ (a + b)) := by
          rw [Units.mul_inv, one_mul, ← map_mul, ← pow_add]
  have hdvd : p ∣ g ^ (a + b) := ⟨q, hpq.symm⟩
  obtain ⟨r, -, hassoc⟩ := (dvd_prime_pow hg.prime (a + b)).mp hdvd
  obtain ⟨u, hu⟩ := hassoc.symm
  obtain ⟨c, hc_ne, hc_eq⟩ : ∃ c : ℝ, c ≠ 0 ∧ (u : Polynomial ℝ) = C c := by
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit u.isUnit
    refine ⟨(u : Polynomial ℝ).coeff 0, ?_, ?_⟩
    · intro h0
      have hu0 : (u : Polynomial ℝ) = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, h0, map_zero]
      exact u.ne_zero hu0
    · exact Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hp_eq : p = C c * g ^ r := by
    rw [← hu, hc_eq, mul_comm]
  refine ⟨c, (r : ℤ) - (a : ℤ), hc_ne, ?_⟩
  let gu : (Localization.Away g)ˣ := (IsLocalization.Away.algebraMap_isUnit g).unit
  have hgu : (gu : Localization.Away g) = algebraMap (Polynomial ℝ) (Localization.Away g) g := rfl
  have hmul : (w : Localization.Away g) * (gu : Localization.Away g) ^ a =
      algebraMap ℝ (Localization.Away g) c * (gu : Localization.Away g) ^ r := by
    rw [hgu, ← map_pow, hp, hp_eq, map_mul, map_pow]
    rfl
  calc
    (w : Localization.Away g)
      = ((w : Localization.Away g) * (gu : Localization.Away g) ^ a) *
          ((gu⁻¹ : (Localization.Away g)ˣ) : Localization.Away g) ^ a := by
          rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
    _ = (algebraMap ℝ (Localization.Away g) c * (gu : Localization.Away g) ^ r) *
          ((gu⁻¹ : (Localization.Away g)ˣ) : Localization.Away g) ^ a := by rw [hmul]
    _ = algebraMap ℝ (Localization.Away g) c *
          ((gu ^ ((r : ℤ) - (a : ℤ)) : (Localization.Away g)ˣ) : Localization.Away g) := by
          rw [mul_assoc, zpow_sub, Units.val_mul, zpow_natCast, zpow_natCast,
            Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val]

lemma isEmpty_iso_affinePlus_affineMinus : IsEmpty (affinePlus ≅ affineMinus) := by
  refine ⟨fun e => ?_⟩
  let isoLeft : Spec (.of (affineRing removalPlus)) ≅ Spec (.of (affineRing removalMinus)) :=
    (Over.forget _).mapIso e
  let ringCatIso : CommRingCat.of (affineRing removalMinus) ≅ CommRingCat.of (affineRing removalPlus) :=
    (Scheme.Spec.preimageIso isoLeft).unop
  let ringIso : affineRing removalMinus ≃+* affineRing removalPlus :=
    ringCatIso.commRingCatIsoToRingEquiv
  have hcomm : ∀ a : Quad,
      ringIso (algebraMap Quad (affineRing removalMinus) a) =
        algebraMap Quad (affineRing removalPlus) a := by
    intro a
    have hmap : Spec.map ringCatIso.hom = isoLeft.hom := by
      change Scheme.Spec.map (Scheme.Spec.preimageIso isoLeft).hom = isoLeft.hom
      exact Scheme.Spec.map_preimage isoLeft.hom
    have hw : Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing removalMinus)) ≫ ringCatIso.hom) =
        Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing removalPlus))) := by
      rw [Spec.map_comp, hmap]
      exact e.hom.w
    have hring : CommRingCat.ofHom (algebraMap Quad (affineRing removalMinus)) ≫ ringCatIso.hom =
        CommRingCat.ofHom (algebraMap Quad (affineRing removalPlus)) :=
      Quiver.Hom.op_inj (Scheme.Spec.map_injective hw)
    exact ConcreteCategory.congr_hom hring a
  let φ : affineRing removalMinus ≃ₐ[Quad] affineRing removalPlus :=
    AlgEquiv.ofRingEquiv (f := ringIso) hcomm
  let fR : Polynomial ℝ := removalMinus.map quadToReal.toRingHom
  let gR : Polynomial ℝ := removalPlus.map quadToReal.toRingHom
  have hfR : fR = X ^ 2 - C (Real.sqrt 2) := by
    simp [fR, removalMinus, quadToReal_d]
  have hgR : gR = X ^ 2 + C (Real.sqrt 2) := by
    simp [gR, removalPlus, quadToReal_d]
  let ψ : Localization.Away fR ≃ₐ[ℝ] Localization.Away gR :=
    AlgEquiv.ofAlgHom (realBaseChange φ.toAlgHom) (realBaseChange φ.symm.toAlgHom)
      (AlgHom.ext (realBaseChange_comp_id φ.symm))
      (AlgHom.ext (realBaseChange_comp_id φ))
  let α : ℝ := Real.sqrt (Real.sqrt 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hα_sq : α ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
  have hfactor : (X - C α) * (X + C α) = fR := by
    rw [hfR]
    have : C α * C α = C (Real.sqrt 2) := by
      rw [← map_mul, ← sq, hα_sq]
    linear_combination -this
  have hunit_fR : IsUnit (algebraMap (Polynomial ℝ) (Localization.Away fR) fR) :=
    IsLocalization.Away.algebraMap_isUnit fR
  have hunit_mul : IsUnit (algebraMap (Polynomial ℝ) (Localization.Away fR) (X - C α) *
      algebraMap (Polynomial ℝ) (Localization.Away fR) (X + C α)) := by
    rw [← map_mul, hfactor]
    exact hunit_fR
  have hunit_u : IsUnit (algebraMap (Polynomial ℝ) (Localization.Away fR) (X - C α)) :=
    isUnit_of_mul_isUnit_left hunit_mul
  have hunit_v : IsUnit (algebraMap (Polynomial ℝ) (Localization.Away fR) (X + C α)) :=
    isUnit_of_mul_isUnit_right hunit_mul
  let u : (Localization.Away fR)ˣ := hunit_u.unit
  let v : (Localization.Away fR)ˣ := hunit_v.unit
  have hgR_irr : Irreducible gR := hgR ▸ irreducible_X_sq_add_sqrt_two
  obtain ⟨c1, k1, hc1, hu1⟩ := unit_of_localization_away_irreducible hgR_irr (Units.map ψ.toRingHom.toMonoidHom u)
  obtain ⟨c2, k2, hc2, hv2⟩ := unit_of_localization_away_irreducible hgR_irr (Units.map ψ.toRingHom.toMonoidHom v)
  have hfR_ne : fR ≠ 0 := by
    rw [hfR]
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hinj_fR : Function.Injective (algebraMap (Polynomial ℝ) (Localization.Away fR)) :=
    IsLocalization.injective (M := Submonoid.powers fR) (Localization.Away fR) (by
      rintro _ ⟨n, rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hfR_ne))
  by_cases hk1 : k1 = 0
  · subst hk1
    simp only [zpow_zero, Units.val_one, mul_one] at hu1
    have hψu : ψ (u : Localization.Away fR) = ψ (algebraMap ℝ (Localization.Away fR) c1) := by
      rw [ψ.commutes]
      exact hu1
    have hu_eq : (u : Localization.Away fR) = algebraMap ℝ (Localization.Away fR) c1 :=
      ψ.injective hψu
    have hpoly : (X - C α : Polynomial ℝ) = C c1 := hinj_fR hu_eq
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 1) hpoly
    simp at hcoeff
  · by_cases hk2 : k2 = 0
    · subst hk2
      simp only [zpow_zero, Units.val_one, mul_one] at hv2
      have hψv : ψ (v : Localization.Away fR) = ψ (algebraMap ℝ (Localization.Away fR) c2) := by
        rw [ψ.commutes]
        exact hv2
      have hv_eq : (v : Localization.Away fR) = algebraMap ℝ (Localization.Away fR) c2 :=
        ψ.injective hψv
      have hpoly : (X + C α : Polynomial ℝ) = C c2 := hinj_fR hv_eq
      have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 1) hpoly
      simp at hcoeff
    · let gu : (Localization.Away gR)ˣ := (IsLocalization.Away.algebraMap_isUnit gR).unit
      let c1u : ℝˣ := Units.mk0 c1 hc1
      let c2u : ℝˣ := Units.mk0 c2 hc2
      let algR : ℝˣ →* (Localization.Away gR)ˣ := Units.map (algebraMap ℝ (Localization.Away gR)).toMonoidHom
      have hu1' : Units.map ψ.toRingHom.toMonoidHom u = algR c1u * gu ^ k1 := by
        ext; exact hu1
      have hv2' : Units.map ψ.toRingHom.toMonoidHom v = algR c2u * gu ^ k2 := by
        ext; exact hv2
      let cu : ℝˣ := c1u ^ k2 * (c2u ^ k1)⁻¹
      have hψ_rel : Units.map ψ.toRingHom.toMonoidHom (u ^ k2 * (v ^ k1)⁻¹) = algR cu := by
        rw [map_mul, map_inv, map_zpow, map_zpow, hu1', hv2', mul_zpow, mul_zpow, mul_inv,
          ← zpow_mul, ← zpow_mul, mul_comm k1 k2]
        have hcancel :
            algR c1u ^ k2 * gu ^ (k2 * k1) * ((algR c2u ^ k1)⁻¹ * (gu ^ (k2 * k1))⁻¹) =
              algR c1u ^ k2 * (algR c2u ^ k1)⁻¹ := by
          calc
            algR c1u ^ k2 * gu ^ (k2 * k1) * ((algR c2u ^ k1)⁻¹ * (gu ^ (k2 * k1))⁻¹)
              = algR c1u ^ k2 * (algR c2u ^ k1)⁻¹ * (gu ^ (k2 * k1) * (gu ^ (k2 * k1))⁻¹) := by ac_rfl
            _ = algR c1u ^ k2 * (algR c2u ^ k1)⁻¹ := by rw [mul_inv_cancel, mul_one]
        rw [hcancel]
        simp [cu, map_mul, map_inv, map_zpow]
      have hrel_u : (u ^ k2 * (v ^ k1)⁻¹ : (Localization.Away fR)ˣ) =
          Units.map (algebraMap ℝ (Localization.Away fR)).toMonoidHom cu := by
        apply Units.ext
        apply ψ.injective
        have h1 : ψ ((u ^ k2 * (v ^ k1)⁻¹ : (Localization.Away fR)ˣ) : Localization.Away fR) =
            (algR cu : Localization.Away gR) := by
          rw [← hψ_rel]
          rfl
        rw [h1]
        change (algebraMap ℝ (Localization.Away gR) (cu : ℝ)) =
          ψ (algebraMap ℝ (Localization.Away fR) (cu : ℝ))
        exact (ψ.commutes (cu : ℝ)).symm
      have hrel : (u ^ k2 : (Localization.Away fR)ˣ) =
          Units.map (algebraMap ℝ (Localization.Away fR)).toMonoidHom cu * v ^ k1 := by
        rw [← hrel_u, mul_assoc, inv_mul_cancel, mul_one]
      let m : ℕ := k2.natAbs
      let n : ℕ := k1.natAbs
      have hm : m ≠ 0 := Int.natAbs_ne_zero.mpr hk2
      have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hk1
      have hval_u : (u : Localization.Away fR) = algebraMap (Polynomial ℝ) (Localization.Away fR) (X - C α) := rfl
      have hval_v : (v : Localization.Away fR) = algebraMap (Polynomial ℝ) (Localization.Away fR) (X + C α) := rfl
      have hval_c : algebraMap ℝ (Localization.Away fR) (cu : ℝ) =
          algebraMap (Polynomial ℝ) (Localization.Away fR) (C (cu : ℝ)) := rfl
      rcases Int.natAbs_eq k2 with hk2_pos | hk2_neg <;>
      rcases Int.natAbs_eq k1 with hk1_pos | hk1_neg
      · have hrel_val : (u : Localization.Away fR) ^ m =
            algebraMap ℝ (Localization.Away fR) (cu : ℝ) * (v : Localization.Away fR) ^ n := by
          have := congrArg Units.val hrel
          rw [show k2 = (m : ℤ) by omega, show k1 = (n : ℤ) by omega] at this
          simpa using this
        have hpoly : (X - C α : Polynomial ℝ) ^ m = C (cu : ℝ) * (X + C α) ^ n := by
          apply hinj_fR
          simpa [hval_u, hval_v, hval_c] using hrel_val
        have hev := congrArg (Polynomial.eval α) hpoly
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          sub_self, zero_pow hm, Polynomial.eval_mul, Polynomial.eval_add] at hev
        have hpos : (α + α) ^ n ≠ 0 := pow_ne_zero n (by linarith)
        exact mul_ne_zero cu.ne_zero hpos hev.symm
      · have hrel_val : (u : Localization.Away fR) ^ m * (v : Localization.Away fR) ^ n =
            algebraMap ℝ (Localization.Away fR) (cu : ℝ) := by
          have hrel' : u ^ k2 * v ^ (-k1) =
              Units.map (algebraMap ℝ (Localization.Away fR)).toMonoidHom cu := by
            rw [hrel, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
          have := congrArg Units.val hrel'
          rw [show k2 = (m : ℤ) by omega, show -k1 = (n : ℤ) by omega] at this
          simpa using this
        have hpoly : (X - C α : Polynomial ℝ) ^ m * (X + C α) ^ n = C (cu : ℝ) := by
          apply hinj_fR
          simpa [hval_u, hval_v, hval_c] using hrel_val
        have hev := congrArg (Polynomial.eval α) hpoly
        simp [zero_pow hm] at hev
        exact cu.ne_zero hev.symm
      · have hrel_val : (1 : Localization.Away fR) =
            algebraMap ℝ (Localization.Away fR) (cu : ℝ) *
              (u : Localization.Away fR) ^ m * (v : Localization.Away fR) ^ n := by
          have hrel' : (1 : (Localization.Away fR)ˣ) =
              Units.map (algebraMap ℝ (Localization.Away fR)).toMonoidHom cu * u ^ (-k2) * v ^ k1 := by
            calc
              (1 : (Localization.Away fR)ˣ) = u ^ k2 * u ^ (-k2) := by
                rw [← zpow_add, add_neg_cancel, zpow_zero]
              _ = Units.map (algebraMap ℝ (Localization.Away fR)).toMonoidHom cu * v ^ k1 * u ^ (-k2) := by
                rw [hrel]
              _ = _ := by ac_rfl
          have := congrArg Units.val hrel'
          rw [show k1 = (n : ℤ) by omega, show -k2 = (m : ℤ) by omega] at this
          simpa [mul_assoc] using this
        have hpoly : (1 : Polynomial ℝ) = C (cu : ℝ) * (X - C α) ^ m * (X + C α) ^ n := by
          apply hinj_fR
          simpa [hval_u, hval_v, hval_c, mul_assoc] using hrel_val
        have hev := congrArg (Polynomial.eval α) hpoly
        simp [zero_pow hm] at hev
      · have hrel_val : (v : Localization.Away fR) ^ n =
            algebraMap ℝ (Localization.Away fR) (cu : ℝ) * (u : Localization.Away fR) ^ m := by
          have hrel' : v ^ (-k1) =
              Units.map (algebraMap ℝ (Localization.Away fR)).toMonoidHom cu * u ^ (-k2) := by
            calc
              v ^ (-k1) = u ^ k2 * u ^ (-k2) * v ^ (-k1) := by
                rw [← zpow_add, add_neg_cancel, zpow_zero, one_mul]
              _ = Units.map (algebraMap ℝ (Localization.Away fR)).toMonoidHom cu * v ^ k1 * u ^ (-k2) * v ^ (-k1) := by
                rw [hrel]
              _ = Units.map (algebraMap ℝ (Localization.Away fR)).toMonoidHom cu * u ^ (-k2) * (v ^ k1 * v ^ (-k1)) := by
                ac_rfl
              _ = Units.map (algebraMap ℝ (Localization.Away fR)).toMonoidHom cu * u ^ (-k2) := by
                rw [← zpow_add, add_neg_cancel, zpow_zero, mul_one]
          have := congrArg Units.val hrel'
          rw [show -k1 = (n : ℤ) by omega, show -k2 = (m : ℤ) by omega] at this
          simpa using this
        have hpoly : (X + C α : Polynomial ℝ) ^ n = C (cu : ℝ) * (X - C α) ^ m := by
          apply hinj_fR
          simpa [hval_u, hval_v, hval_c] using hrel_val
        have hev := congrArg (Polynomial.eval α) hpoly
        simp [zero_pow hm] at hev
        linarith

end NonIsomorphic

section OrbitBijections

noncomputable local instance (n : ℕ) : GradedAlgebra (grading Quad n) := MvPolynomial.gradedAlgebra

noncomputable def quadConjAlg : Quad →ₐ[ℚ] Quad :=
  QuadraticAlgebra.lift ⟨-d, by
    ext <;> simp [d, QuadraticAlgebra.omega] <;> rfl⟩

lemma quadConjAlg_d : quadConjAlg d = -d := by
  change (0 : ℚ) • (1 : Quad) + (1 : ℚ) • (-d) = -d
  simp

lemma quadConjAlg_comp_self : quadConjAlg.comp quadConjAlg = AlgHom.id ℚ Quad := by
  apply QuadraticAlgebra.algHom_ext
  change quadConjAlg (quadConjAlg d) = d
  rw [quadConjAlg_d, map_neg, quadConjAlg_d, neg_neg]

noncomputable def quadConj : Quad ≃+* Quad :=
  (AlgEquiv.ofAlgHom quadConjAlg quadConjAlg quadConjAlg_comp_self quadConjAlg_comp_self).toRingEquiv

lemma quadConj_d : quadConj d = -d := quadConjAlg_d

lemma quadConj_quadConj (a : Quad) : quadConj (quadConj a) = a :=
  AlgHom.congr_fun quadConjAlg_comp_self a

noncomputable def specConj : Spec (.of Quad) ≅ Spec (.of Quad) :=
  Scheme.Spec.mapIso quadConj.toCommRingCatIso.op

lemma specConj_hom : specConj.hom = Spec.map (CommRingCat.ofHom quadConj.toRingHom) := rfl

lemma specConj_inv_eq_hom : specConj.inv = specConj.hom := rfl

noncomputable def overConjEquiv : Over (Spec (.of Quad)) ≌ Over (Spec (.of Quad)) :=
  Over.mapIso specConj

lemma map_preOrbit_equiv {C : Type*} [Category C] (E : C ≌ C)
    {P X Y : C} (eP : E.functor.obj P ≅ P) (eX : E.functor.obj X ≅ Y) :
    Nonempty (mapsFrom P X ≃ mapsFrom P Y) := by
  let toFun : (P ⟶ X) → (P ⟶ Y) := fun f => eP.inv ≫ E.functor.map f ≫ eX.hom
  let invFun : (P ⟶ Y) → (P ⟶ X) := fun g =>
    E.functor.preimage (eP.hom ≫ g ≫ eX.inv)
  have hto : ∀ f₁ f₂, (preOrbitSetoid P X).r f₁ f₂ → (preOrbitSetoid P Y).r (toFun f₁) (toFun f₂) := by
    rintro f₁ f₂ ⟨a, rfl⟩
    refine ⟨eP.symm ≪≫ E.functor.mapIso a ≪≫ eP, ?_⟩
    simp [toFun, Category.assoc]
  have hinv : ∀ g₁ g₂, (preOrbitSetoid P Y).r g₁ g₂ → (preOrbitSetoid P X).r (invFun g₁) (invFun g₂) := by
    rintro g₁ g₂ ⟨a, rfl⟩
    refine ⟨E.functor.preimageIso (eP ≪≫ a ≪≫ eP.symm), ?_⟩
    apply E.functor.map_injective
    simp [invFun, Category.assoc]
  refine ⟨Equiv.ofBijective (Quotient.map' toFun hto) ?_⟩
  have hleft : ∀ x : mapsFrom P X, Quotient.map' invFun hinv (Quotient.map' toFun hto x) = x := by
    intro x
    induction x using Quotient.inductionOn' with
    | h f =>
      apply Quotient.sound'
      refine ⟨Iso.refl P, ?_⟩
      simp only [Iso.refl_hom, Category.id_comp, invFun, toFun]
      apply E.functor.map_injective
      simp [Category.assoc]
  have hright : ∀ y : mapsFrom P Y, Quotient.map' toFun hto (Quotient.map' invFun hinv y) = y := by
    intro y
    induction y using Quotient.inductionOn' with
    | h g =>
      apply Quotient.sound'
      refine ⟨Iso.refl P, ?_⟩
      simp only [Iso.refl_hom, Category.id_comp, toFun, invFun, Functor.map_preimage,
        Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact Function.bijective_iff_has_inverse.mpr ⟨Quotient.map' invFun hinv, hleft, hright⟩

lemma map_postOrbit_equiv {C : Type*} [Category C] (E : C ≌ C)
    {P X Y : C} (eP : E.functor.obj P ≅ P) (eX : E.functor.obj X ≅ Y) :
    Nonempty (mapsTo X P ≃ mapsTo Y P) := by
  let toFun : (X ⟶ P) → (Y ⟶ P) := fun f => eX.inv ≫ E.functor.map f ≫ eP.hom
  let invFun : (Y ⟶ P) → (X ⟶ P) := fun g =>
    E.functor.preimage (eX.hom ≫ g ≫ eP.inv)
  have hto : ∀ f₁ f₂, (postOrbitSetoid X P).r f₁ f₂ → (postOrbitSetoid Y P).r (toFun f₁) (toFun f₂) := by
    rintro f₁ f₂ ⟨a, rfl⟩
    refine ⟨eP.symm ≪≫ E.functor.mapIso a ≪≫ eP, ?_⟩
    simp [toFun, Category.assoc]
  have hinv : ∀ g₁ g₂, (postOrbitSetoid Y P).r g₁ g₂ → (postOrbitSetoid X P).r (invFun g₁) (invFun g₂) := by
    rintro g₁ g₂ ⟨a, rfl⟩
    refine ⟨E.functor.preimageIso (eP ≪≫ a ≪≫ eP.symm), ?_⟩
    apply E.functor.map_injective
    simp [invFun, Category.assoc]
  refine ⟨Equiv.ofBijective (Quotient.map' toFun hto) ?_⟩
  have hleft : ∀ x : mapsTo X P, Quotient.map' invFun hinv (Quotient.map' toFun hto x) = x := by
    intro x
    induction x using Quotient.inductionOn' with
    | h f =>
      apply Quotient.sound'
      refine ⟨Iso.refl P, ?_⟩
      simp only [Iso.refl_hom, Category.comp_id, invFun, toFun]
      apply E.functor.map_injective
      simp [Category.assoc]
  have hright : ∀ y : mapsTo Y P, Quotient.map' toFun hto (Quotient.map' invFun hinv y) = y := by
    intro y
    induction y using Quotient.inductionOn' with
    | h g =>
      apply Quotient.sound'
      refine ⟨Iso.refl P, ?_⟩
      simp only [Iso.refl_hom, Category.comp_id, toFun, invFun, Functor.map_preimage,
        Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact Function.bijective_iff_has_inverse.mpr ⟨Quotient.map' invFun hinv, hleft, hright⟩

noncomputable def affineRingConj : affineRing removalMinus ≃+* affineRing removalPlus := by
  let polyConj : Polynomial Quad →+* Polynomial Quad := Polynomial.mapRingHom quadConj.toRingHom
  have hmp : polyConj removalMinus = removalPlus := by
    simp [polyConj, removalMinus, removalPlus, quadConj_d, sub_eq_add_neg]
  have hpm : polyConj removalPlus = removalMinus := by
    simp [polyConj, removalMinus, removalPlus, quadConj_d, sub_eq_add_neg]
  let toPlus : Polynomial Quad →+* affineRing removalPlus :=
    (algebraMap (Polynomial Quad) (affineRing removalPlus)).comp polyConj
  let toMinus : Polynomial Quad →+* affineRing removalMinus :=
    (algebraMap (Polynomial Quad) (affineRing removalMinus)).comp polyConj
  let fwd : affineRing removalMinus →+* affineRing removalPlus :=
    IsLocalization.Away.lift (g := toPlus) removalMinus (by
      change IsUnit (algebraMap (Polynomial Quad) (affineRing removalPlus) (polyConj removalMinus))
      rw [hmp]
      exact IsLocalization.Away.algebraMap_isUnit removalPlus)
  let bwd : affineRing removalPlus →+* affineRing removalMinus :=
    IsLocalization.Away.lift (g := toMinus) removalPlus (by
      change IsUnit (algebraMap (Polynomial Quad) (affineRing removalMinus) (polyConj removalPlus))
      rw [hpm]
      exact IsLocalization.Away.algebraMap_isUnit removalMinus)
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers removalPlus)
    apply Polynomial.ringHom_ext'
    · ext a
      simp [fwd, bwd, toPlus, toMinus, polyConj, quadConj_quadConj]
    · simp [fwd, bwd, toPlus, toMinus, polyConj]
  · apply IsLocalization.ringHom_ext (Submonoid.powers removalMinus)
    apply Polynomial.ringHom_ext'
    · ext a
      simp [fwd, bwd, toPlus, toMinus, polyConj, quadConj_quadConj]
    · simp [fwd, bwd, toPlus, toMinus, polyConj]

noncomputable def overConjAffineIso :
    overConjEquiv.functor.obj affinePlus ≅ affineMinus := by
  let leftIso : affinePlus.left ≅ affineMinus.left :=
    Scheme.Spec.mapIso affineRingConj.toCommRingCatIso.op
  refine Over.isoMk leftIso ?_
  change Spec.map (CommRingCat.ofHom affineRingConj.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing removalMinus))) =
    Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing removalPlus))) ≫ specConj.hom
  rw [specConj_hom, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  change affineRingConj (algebraMap (Polynomial Quad) (affineRing removalMinus) (C a)) =
    algebraMap (Polynomial Quad) (affineRing removalPlus) (C (quadConj a))
  simp [affineRingConj]

noncomputable def mvConjGraded (n : ℕ) : grading Quad n →+*ᵍ grading Quad n where
  toRingHom := MvPolynomial.map quadConj.toRingHom
  map_mem {i x} hx := MvPolynomial.IsHomogeneous.map hx quadConj.toRingHom

lemma mvConjGraded_comp_self (n : ℕ) :
    (mvConjGraded n).comp (mvConjGraded n) = GradedRingHom.id (grading Quad n) := by
  apply GradedRingHom.ext
  intro x
  change MvPolynomial.map quadConj.toRingHom (MvPolynomial.map quadConj.toRingHom x) = x
  rw [MvPolynomial.map_map]
  have hid : quadConj.toRingHom.comp quadConj.toRingHom = RingHom.id Quad :=
    RingHom.ext quadConj_quadConj
  rw [hid, MvPolynomial.map_id]

lemma mvConjGraded_irrelevant (n : ℕ) :
    HomogeneousIdeal.irrelevant (grading Quad n) ≤
      (HomogeneousIdeal.irrelevant (grading Quad n)).map (mvConjGraded n) := by
  intro x hx
  have hx' : mvConjGraded n x ∈ HomogeneousIdeal.irrelevant (grading Quad n) := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at hx ⊢
    rw [← GradedRingHom.map_directSumDecompose, hx, map_zero]
  have hmem : (mvConjGraded n) ((mvConjGraded n) x) ∈
      (HomogeneousIdeal.irrelevant (grading Quad n)).map (mvConjGraded n) :=
    Ideal.mem_map_of_mem _ hx'
  have hcomp : mvConjGraded n (mvConjGraded n x) = x :=
    RingHom.congr_fun (congrArg GradedRingHom.toRingHom (mvConjGraded_comp_self n)) x
  rwa [hcomp] at hmem

lemma mvConjGraded_constants (n : ℕ) (a : Quad) :
    mvConjGraded n ((constants Quad n a : grading Quad n 0) : MvPolynomial (Fin (n + 1)) Quad) =
      ((constants Quad n (quadConj a) : grading Quad n 0) : MvPolynomial (Fin (n + 1)) Quad) := by
  let ψ : Quad →+* MvPolynomial (Fin (n + 1)) Quad :=
    { toFun := fun z => ((constants Quad n z : grading Quad n 0) : MvPolynomial (Fin (n + 1)) Quad)
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_zero' := by simp
      map_add' := fun x y => by simp }
  let τ : Quad →+* Quad := MvPolynomial.constantCoeff.comp ψ
  have hψC : ∀ z : Quad, ((constants Quad n z : grading Quad n 0) : MvPolynomial (Fin (n + 1)) Quad) =
      MvPolynomial.C (τ z) := by
    intro z
    have hdeg0 : ((constants Quad n z : grading Quad n 0) : MvPolynomial (Fin (n + 1)) Quad).totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous _).2 (constants Quad n z).2
    have hC := (MvPolynomial.totalDegree_eq_zero_iff_eq_C).1 hdeg0
    rw [hC]
    rfl
  have hτ_sq : τ d ^ 2 = d ^ 2 := by
    rw [← map_pow]
    have hd2 : d ^ 2 = (2 : Quad) := by
      ext <;> simp [d, QuadraticAlgebra.omega, sq] <;> rfl
    rw [hd2, map_ofNat]
  have hτ_d : τ d = d ∨ τ d = -d := by
    have h0 : (τ d - d) * (τ d + d) = 0 := by
      linear_combination hτ_sq
    rcases mul_eq_zero.mp h0 with h | h
    · left; linear_combination h
    · right; linear_combination h
  have hτ_comm : quadConj.toRingHom.comp τ = τ.comp quadConj.toRingHom := by
    let τAlg : Quad →ₐ[ℚ] Quad := τ.toRatAlgHom
    have hAlg : quadConjAlg.comp τAlg = τAlg.comp quadConjAlg := by
      apply QuadraticAlgebra.algHom_ext
      change quadConj (τ d) = τ (quadConj d)
      rw [quadConj_d, map_neg]
      rcases hτ_d with h | h
      · rw [h, quadConj_d]
      · rw [h, map_neg, quadConj_d, neg_neg]
    exact congrArg AlgHom.toRingHom hAlg
  rw [hψC a, hψC (quadConj a)]
  change MvPolynomial.map quadConj.toRingHom (MvPolynomial.C (τ a)) = MvPolynomial.C (τ (quadConj a))
  rw [MvPolynomial.map_C]
  congr 1
  exact RingHom.congr_fun hτ_comm a

noncomputable def overConjProjIso (n : ℕ) :
    overConjEquiv.functor.obj (projectiveObject Quad n) ≅ projectiveObject Quad n := by
  let f : grading Quad n →+*ᵍ grading Quad n := mvConjGraded n
  have hf : HomogeneousIdeal.irrelevant (grading Quad n) ≤
      (HomogeneousIdeal.irrelevant (grading Quad n)).map f := mvConjGraded_irrelevant n
  let m : Proj (grading Quad n) ⟶ Proj (grading Quad n) := Proj.map f hf
  have hm_comp : m ≫ m = 𝟙 (Proj (grading Quad n)) := by
    rw [← Proj.map_comp f f hf hf]
    have h1 : f.comp f = GradedRingHom.id (grading Quad n) := mvConjGraded_comp_self n
    have h2 : Proj.map (f.comp f) (HomogeneousIdeal.irrelevant_le_map_comp hf hf) =
        Proj.map (GradedRingHom.id (grading Quad n)) (by simp) := by
      congr 1
    rw [h2, Proj.map_id]
  let leftIso : Proj (grading Quad n) ≅ Proj (grading Quad n) :=
    { hom := m
      inv := m
      hom_inv_id := hm_comp
      inv_hom_id := hm_comp }
  refine Over.isoMk leftIso ?_
  change m ≫ (Proj.toSpecZero (grading Quad n) ≫ Spec.map (CommRingCat.ofHom (constants Quad n))) =
    (Proj.toSpecZero (grading Quad n) ≫ Spec.map (CommRingCat.ofHom (constants Quad n))) ≫ specConj.hom
  refine (Proj.mapAffineOpenCover f hf).openCover.hom_ext _ _ fun ⟨i, ⟨x, hx⟩⟩ => ?_
  change Proj.awayι (grading Quad n) (f x) (f.map_mem hx) i.pos ≫
      (m ≫ (Proj.toSpecZero (grading Quad n) ≫ Spec.map (CommRingCat.ofHom (constants Quad n)))) =
    Proj.awayι (grading Quad n) (f x) (f.map_mem hx) i.pos ≫
      ((Proj.toSpecZero (grading Quad n) ≫ Spec.map (CommRingCat.ofHom (constants Quad n))) ≫ specConj.hom)
  have h1' := Proj.awayι_comp_map f hf i.pos x hx
  have h2' := Proj.awayι_toSpecZero (grading Quad n) x hx i.pos
  have h3' := Proj.awayι_toSpecZero (grading Quad n) (f x) (f.map_mem hx) i.pos
  have hLHS :
      Proj.awayι (grading Quad n) (f x) (f.map_mem hx) i.pos ≫
          (m ≫ (Proj.toSpecZero (grading Quad n) ≫ Spec.map (CommRingCat.ofHom (constants Quad n)))) =
        Spec.map (CommRingCat.ofHom (constants Quad n) ≫
          CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (grading Quad n) (Submonoid.powers x)) ≫
          CommRingCat.ofHom (HomogeneousLocalization.Away.map f x)) := by
    dsimp only [m]
    rw [← Category.assoc, h1', Category.assoc, ← Category.assoc (Proj.awayι (grading Quad n) x hx i.pos),
      h2', ← Spec.map_comp, ← Spec.map_comp, Category.assoc]
  have hRHS :
      Proj.awayι (grading Quad n) (f x) (f.map_mem hx) i.pos ≫
          ((Proj.toSpecZero (grading Quad n) ≫ Spec.map (CommRingCat.ofHom (constants Quad n))) ≫ specConj.hom) =
        Spec.map (CommRingCat.ofHom quadConj.toRingHom ≫
          CommRingCat.ofHom (constants Quad n) ≫
          CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom (grading Quad n) (Submonoid.powers (f x)))) := by
    rw [← Category.assoc, ← Category.assoc, h3', specConj_hom, ← Spec.map_comp, ← Spec.map_comp]
  rw [hLHS, hRHS]
  congr 1
  ext a
  change (HomogeneousLocalization.map f (by rintro _ ⟨k, rfl⟩; exact ⟨k, by simp⟩)
      (HomogeneousLocalization.mk ⟨0, constants Quad n a, ⟨1, SetLike.GradedOne.one_mem⟩, Submonoid.one_mem _⟩)).val =
    (HomogeneousLocalization.mk ⟨0, constants Quad n (quadConj a), ⟨1, SetLike.GradedOne.one_mem⟩, Submonoid.one_mem _⟩).val
  rw [HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  congr 1
  · exact mvConjGraded_constants n a
  · exact Subtype.ext (map_one f)

end OrbitBijections

end OMA.P_mo_297531

theorem OMA.solution : type_of% @OMA.S_mo_297531.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_297531.geometricallyIntegral_affineOver (Polynomial.monic_X_pow_add_C _ (by norm_num))
  · exact OMA.P_mo_297531.geometricallyIntegral_affineOver (Polynomial.monic_X_pow_sub_C _ (by norm_num))
  · exact OMA.P_mo_297531.locallyOfFiniteType_affineOver _
  · exact OMA.P_mo_297531.locallyOfFiniteType_affineOver _
  · exact OMA.P_mo_297531.isEmpty_iso_affinePlus_affineMinus
  · intro n
    exact ⟨OMA.P_mo_297531.map_preOrbit_equiv OMA.P_mo_297531.overConjEquiv
        (OMA.P_mo_297531.overConjProjIso n) OMA.P_mo_297531.overConjAffineIso,
      OMA.P_mo_297531.map_postOrbit_equiv OMA.P_mo_297531.overConjEquiv
        (OMA.P_mo_297531.overConjProjIso n) OMA.P_mo_297531.overConjAffineIso⟩
