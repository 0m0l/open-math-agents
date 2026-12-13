import OMAStatements.S_mo_37521

open OMA.S_mo_37521
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Polynomial

namespace OMA.P_mo_37521

section CurveRingAPI

variable {R : Type} [CommRing R]

lemma cx_mul_cy (a : R) : cx a * cy a = scalar a a := by
  have h : quotientMap a (equation a) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {equation a}) (equation a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  change quotientMap a (polyX R) * quotientMap a (polyY R) = quotientMap a (coefficients R a)
  rw [← map_mul]
  exact sub_eq_zero.mp (by simpa [equation, map_sub] using h)

noncomputable def evalPoly2 {S : Type*} [CommRing S] (φ : R →+* S) (u v : S) : Poly2 R →+* S :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ u) v

@[simp]
lemma evalPoly2_coefficients {S : Type*} [CommRing S] (φ : R →+* S) (u v : S) (r : R) :
    evalPoly2 φ u v (coefficients R r) = φ r := by
  simp [evalPoly2, coefficients]

@[simp]
lemma evalPoly2_polyX {S : Type*} [CommRing S] (φ : R →+* S) (u v : S) :
    evalPoly2 φ u v (polyX R) = u := by
  simp [evalPoly2, polyX]

@[simp]
lemma evalPoly2_polyY {S : Type*} [CommRing S] (φ : R →+* S) (u v : S) :
    evalPoly2 φ u v (polyY R) = v := by
  simp [evalPoly2, polyY]

noncomputable def liftCurveRing {S : Type*} [CommRing S] {a : R}
    (φ : R →+* S) (u v : S) (huv : u * v = φ a) : CurveRing a →+* S :=
  Ideal.Quotient.lift (Ideal.span {equation a}) (evalPoly2 φ u v) (by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    rcases hp with ⟨q, rfl⟩
    rw [map_mul, equation, map_sub, map_mul, evalPoly2_polyX, evalPoly2_polyY,
      evalPoly2_coefficients, huv, sub_self, zero_mul])

@[simp]
lemma liftCurveRing_scalar {S : Type*} [CommRing S] {a : R}
    (φ : R →+* S) (u v : S) (huv : u * v = φ a) (r : R) :
    liftCurveRing φ u v huv (scalar a r) = φ r :=
  evalPoly2_coefficients φ u v r

@[simp]
lemma liftCurveRing_cx {S : Type*} [CommRing S] {a : R}
    (φ : R →+* S) (u v : S) (huv : u * v = φ a) :
    liftCurveRing φ u v huv (cx a) = u :=
  evalPoly2_polyX φ u v

@[simp]
lemma liftCurveRing_cy {S : Type*} [CommRing S] {a : R}
    (φ : R →+* S) (u v : S) (huv : u * v = φ a) :
    liftCurveRing φ u v huv (cy a) = v :=
  evalPoly2_polyY φ u v

lemma curveRing_hom_ext {S : Type*} [CommRing S] {a : R}
    {f g : CurveRing a →+* S}
    (hs : ∀ r, f (scalar a r) = g (scalar a r))
    (hx : f (cx a) = g (cx a))
    (hy : f (cy a) = g (cy a)) : f = g := by
  ext z
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  change f (quotientMap a P) = g (quotientMap a P)
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | monomial n p =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
    have hY : f (quotientMap a Polynomial.X) = g (quotientMap a Polynomial.X) := hy
    rw [hY]
    congr 1
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂]
    | monomial m r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_mul, map_mul,
        map_pow, map_pow, map_pow, map_pow]
      have hR : f (quotientMap a (Polynomial.C (Polynomial.C r))) =
          g (quotientMap a (Polynomial.C (Polynomial.C r))) := hs r
      have hX : f (quotientMap a (Polynomial.C Polynomial.X)) =
          g (quotientMap a (Polynomial.C Polynomial.X)) := hx
      rw [hR, hX]

end CurveRingAPI

section NodeRing

variable {R : Type} [CommRing R]

noncomputable def projX : CurveRing (0 : R) →+* Polynomial R :=
  liftCurveRing Polynomial.C Polynomial.X 0 (by simp)

noncomputable def projY : CurveRing (0 : R) →+* Polynomial R :=
  liftCurveRing Polynomial.C 0 Polynomial.X (by simp)

noncomputable def liftX : Polynomial R →+* CurveRing (0 : R) :=
  Polynomial.eval₂RingHom (scalar 0) (cx 0)

noncomputable def liftY : Polynomial R →+* CurveRing (0 : R) :=
  Polynomial.eval₂RingHom (scalar 0) (cy 0)

lemma projX_comp_liftX : projX.comp (liftX (R := R)) = RingHom.id (Polynomial R) := by
  ext
  · simp [projX, liftX]
  · simp [projX, liftX]

lemma projY_comp_liftY : projY.comp (liftY (R := R)) = RingHom.id (Polynomial R) := by
  ext
  · simp [projY, liftY]
  · simp [projY, liftY]

lemma projX_liftX (p : Polynomial R) : projX (liftX p) = p :=
  RingHom.congr_fun projX_comp_liftX p

lemma projY_liftY (p : Polynomial R) : projY (liftY p) = p :=
  RingHom.congr_fun projY_comp_liftY p

lemma projY_liftX (p : Polynomial R) : projY (liftX p) = Polynomial.C (p.coeff 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | monomial n r =>
    cases n with
    | zero =>
      simp [liftX, projY]
    | succ n =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp [liftX, projY, pow_succ]

lemma projX_coeff_zero_eq_projY_coeff_zero (z : CurveRing (0 : R)) :
    (projX z).coeff 0 = (projY z).coeff 0 := by
  have h : (Polynomial.evalRingHom (0 : R)).comp projX =
      (Polynomial.evalRingHom (0 : R)).comp projY := by
    apply curveRing_hom_ext
    · intro r; simp [projX, projY]
    · simp [projX, projY]
    · simp [projX, projY]
  have h' := RingHom.congr_fun h z
  simpa [Polynomial.coeff_zero_eq_eval_zero] using h'

lemma divX_X_mul (p : Polynomial R) : (Polynomial.X * p).divX = p := by
  ext n
  simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

lemma curveRingZero_reconstruct (z : CurveRing (0 : R)) :
    liftX (projX z) + cy 0 * liftY (projY z).divX = z := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
  change liftX (projX (quotientMap 0 P)) + cy 0 * liftY (projY (quotientMap 0 P)).divX =
    quotientMap 0 P
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.divX_add, mul_add]
    rw [add_add_add_comm, hp, hq]
  | monomial n p =>
    cases n with
    | zero =>
      simp only [Polynomial.monomial_zero_left]
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        simp only [map_add, Polynomial.divX_add, mul_add]
        rw [add_add_add_comm, h₁, h₂]
      | monomial m r =>
        cases m with
        | zero =>
          simp only [Polynomial.monomial_zero_left]
          change liftX (projX (scalar 0 r)) + cy 0 * liftY (projY (scalar 0 r)).divX = scalar 0 r
          simp [projX, projY, liftX, Polynomial.divX_C]
        | succ m =>
          have hq : quotientMap 0 (Polynomial.C (Polynomial.monomial (m + 1) r)) =
              scalar 0 r * cx 0 ^ (m + 1) := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
            rfl
          rw [hq]
          have hpx : projX (scalar 0 r * cx 0 ^ (m + 1)) = Polynomial.C r * Polynomial.X ^ (m + 1) := by
            simp [projX]
          have hpy : projY (scalar 0 r * cx 0 ^ (m + 1)) = 0 := by
            simp [projY, zero_pow (Nat.succ_ne_zero m)]
          rw [hpx, hpy]
          simp [liftX, Polynomial.divX_zero]
    | succ n =>
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add (Polynomial.monomial (n + 1))]
        simp only [map_add, Polynomial.divX_add, mul_add]
        rw [add_add_add_comm, h₁, h₂]
      | monomial m r =>
        cases m with
        | zero =>
          have hq : quotientMap 0 (Polynomial.monomial (n + 1) (Polynomial.monomial 0 r)) =
              scalar 0 r * cy 0 ^ (n + 1) := by
            rw [Polynomial.monomial_zero_left, ← Polynomial.C_mul_X_pow_eq_monomial,
              map_mul, map_pow]
            rfl
          rw [hq]
          have hpx : projX (scalar 0 r * cy 0 ^ (n + 1)) = 0 := by
            simp [projX, zero_pow (Nat.succ_ne_zero n)]
          have hpy : projY (scalar 0 r * cy 0 ^ (n + 1)) = Polynomial.C r * Polynomial.X ^ (n + 1) := by
            simp [projY]
          rw [hpx, hpy]
          have hdiv : (Polynomial.C r * Polynomial.X ^ (n + 1)).divX =
              Polynomial.C r * Polynomial.X ^ n := by
            rw [pow_succ', ← mul_assoc, mul_comm (Polynomial.C r) Polynomial.X, mul_assoc,
              divX_X_mul]
          rw [hdiv]
          simp [liftX, liftY, pow_succ']
          ring
        | succ m =>
          have hq : quotientMap 0 (Polynomial.monomial (n + 1) (Polynomial.monomial (m + 1) r)) = 0 := by
            have h1 : quotientMap 0 (Polynomial.monomial (n + 1) (Polynomial.monomial (m + 1) r)) =
                scalar 0 r * cx 0 ^ (m + 1) * cy 0 ^ (n + 1) := by
              rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
                map_mul, map_pow, map_mul, map_pow, map_mul, map_pow]
              rfl
            rw [h1]
            calc scalar 0 r * cx 0 ^ (m + 1) * cy 0 ^ (n + 1)
                = scalar 0 r * cx 0 ^ m * (cx 0 * cy 0) * cy 0 ^ n := by ring
              _ = 0 := by rw [cx_mul_cy, map_zero, mul_zero, zero_mul]
          rw [hq]
          simp

lemma projX_projY_injective {z₁ z₂ : CurveRing (0 : R)}
    (hx : projX z₁ = projX z₂) (hy : projY z₁ = projY z₂) : z₁ = z₂ := by
  rw [← curveRingZero_reconstruct z₁, ← curveRingZero_reconstruct z₂, hx, hy]

noncomputable def curveRingZeroLinearEquiv :
    letI : Algebra R (CurveRing (0 : R)) := (scalar (0 : R)).toAlgebra
    CurveRing (0 : R) ≃ₗ[R] Polynomial R × Polynomial R := by
  letI : Algebra R (CurveRing (0 : R)) := (scalar (0 : R)).toAlgebra
  refine
    { toFun := fun z => (projX z, (projY z).divX)
      map_add' := fun z₁ z₂ => by
        refine Prod.ext (map_add projX z₁ z₂) ?_
        change (projY (z₁ + z₂)).divX = (projY z₁).divX + (projY z₂).divX
        rw [map_add, Polynomial.divX_add]
      map_smul' := fun r z => by
        change (projX (scalar 0 r * z), (projY (scalar 0 r * z)).divX) =
          (r • projX z, r • (projY z).divX)
        refine Prod.ext ?_ ?_
        · simp [projX, Algebra.smul_def]
        · simp [projY, Algebra.smul_def, Polynomial.divX_C_mul]
      invFun := fun pq => liftX pq.1 + cy 0 * liftY pq.2
      left_inv := fun z => curveRingZero_reconstruct z
      right_inv := fun pq => by
        refine Prod.ext ?_ ?_
        · dsimp only
          rw [map_add, map_mul, projX_liftX]
          simp [projX]
        · dsimp only
          rw [map_add, map_mul, projY_liftX, projY_liftY, Polynomial.divX_add, Polynomial.divX_C,
            zero_add]
          have hcy : projY (cy (0 : R)) = Polynomial.X := by simp [projY]
          rw [hcy]
          exact divX_X_mul pq.2 }

lemma curveRingZero_complex_unit (u : CurveRing (0 : ℂ)) (hu : IsUnit u) :
    u = 1 ∨ IsUnit (u - 1) := by
  have hux : IsUnit (projX u) := hu.map projX
  have huy : IsUnit (projY u) := hu.map projY
  rw [Polynomial.isUnit_iff] at hux huy
  rcases hux with ⟨a, ha, hax⟩
  rcases huy with ⟨b, hb, hby⟩
  have hab : a = b := by
    have h0 := projX_coeff_zero_eq_projY_coeff_zero u
    rw [← hax, ← hby] at h0
    simpa using h0
  subst hab
  have hu_eq : u = scalar 0 a := by
    apply projX_projY_injective
    · rw [← hax]; simp [projX]
    · rw [← hby]; simp [projY]
  by_cases ha1 : a = 1
  · left
    rw [hu_eq, ha1, map_one]
  · right
    rw [hu_eq, ← map_one (scalar (0 : ℂ)), ← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ha1)).map (scalar 0)

end NodeRing

section FlatAndSurjective

lemma flat_exampleFamily : Flat exampleFamily := by
  unfold exampleFamily
  rw [Flat.SpecMap_iff]
  change (punctScalar parameter).Flat
  unfold punctScalar
  apply RingHom.Flat.comp
  · letI : Algebra BaseRing (CurveRing (0 : BaseRing)) := (scalar (0 : BaseRing)).toAlgebra
    rw [show scalar (0 : BaseRing) = algebraMap BaseRing (CurveRing (0 : BaseRing)) from rfl]
    rw [RingHom.flat_algebraMap_iff]
    haveI : Module.Free BaseRing (CurveRing (0 : BaseRing)) :=
      Module.Free.of_equiv (curveRingZeroLinearEquiv (R := BaseRing)).symm
    infer_instance
  · exact RingHom.Flat.holdsForLocalizationAway (Punctured parameter) (cut parameter)

noncomputable def evalZeroCurve : CurveRing (0 : BaseRing) →+* BaseRing :=
  liftCurveRing (RingHom.id BaseRing) 0 0 (by simp)

lemma evalZeroCurve_cut : evalZeroCurve (cut parameter) = 1 := by
  simp [cut, evalZeroCurve]

noncomputable def sectionPunct : Punctured parameter →+* BaseRing :=
  IsLocalization.Away.lift (cut parameter) (g := evalZeroCurve)
    (by rw [evalZeroCurve_cut]; exact isUnit_one)

lemma sectionPunct_comp_punctScalar :
    sectionPunct.comp (punctScalar parameter) = RingHom.id BaseRing := by
  refine RingHom.ext fun p => ?_
  change sectionPunct (algebraMap (CurveRing (0 : BaseRing)) (Punctured parameter) (scalar 0 p)) = p
  rw [sectionPunct, IsLocalization.Away.lift_eq]
  simp [evalZeroCurve]

lemma surjective_exampleFamily : Surjective exampleFamily := by
  have hsec : Spec.map (CommRingCat.ofHom sectionPunct) ≫ exampleFamily = 𝟙 Line := by
    unfold exampleFamily catPunctScalar
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, sectionPunct_comp_punctScalar]
    exact Spec.map_id _
  refine ⟨fun y => ⟨(Spec.map (CommRingCat.ofHom sectionPunct)) y, ?_⟩⟩
  have h := congrArg (fun f : Line ⟶ Line => f y) hsec
  simpa using h

end FlatAndSurjective

section PushoutSquares

noncomputable def baseChangeNode (c : ℂ) : CurveRing (0 : BaseRing) →+* CurveRing (0 : ℂ) :=
  liftCurveRing ((scalar (0 : ℂ)).comp (Polynomial.evalRingHom c)) (cx 0) (cy 0)
    (by simp [cx_mul_cy])

lemma baseChangeNode_cut (c : ℂ) : baseChangeNode c (cut parameter) = cut c := by
  simp [cut, baseChangeNode, parameter]

noncomputable def baseChangePunct (c : ℂ) : Punctured parameter →+* Punctured c :=
  IsLocalization.Away.lift (cut parameter)
    (g := (algebraMap (CurveRing (0 : ℂ)) (Punctured c)).comp (baseChangeNode c))
    (by
      change IsUnit (algebraMap (CurveRing (0 : ℂ)) (Punctured c) (baseChangeNode c (cut parameter)))
      rw [baseChangeNode_cut]
      exact IsLocalization.Away.algebraMap_isUnit (cut c))

lemma isPushout_punct (c : ℂ) :
    IsPushout
      (catPunctScalar parameter)
      (CommRingCat.ofHom (Polynomial.evalRingHom c))
      (CommRingCat.ofHom (baseChangePunct c))
      (catPunctScalar c) := by
  have hw : catPunctScalar parameter ≫ CommRingCat.ofHom (baseChangePunct c) =
      CommRingCat.ofHom (Polynomial.evalRingHom c) ≫ catPunctScalar c := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1
    refine RingHom.ext fun p => ?_
    change baseChangePunct c (algebraMap (CurveRing (0 : BaseRing)) (Punctured parameter) (scalar 0 p)) =
      algebraMap (CurveRing (0 : ℂ)) (Punctured c) (scalar 0 (Polynomial.eval c p))
    rw [baseChangePunct, IsLocalization.Away.lift_eq]
    simp [baseChangeNode]
  let gCurveOf (s : PushoutCocone (catPunctScalar parameter)
      (CommRingCat.ofHom (Polynomial.evalRingHom c))) : CurveRing (0 : ℂ) →+* s.pt :=
    liftCurveRing s.inr.hom
      (s.inl.hom (algebraMap (CurveRing (0 : BaseRing)) (Punctured parameter) (cx 0)))
      (s.inl.hom (algebraMap (CurveRing (0 : BaseRing)) (Punctured parameter) (cy 0)))
      (by
        rw [← map_mul, ← map_mul, cx_mul_cy, map_zero, map_zero, map_zero, map_zero])
  have hunitOf (s : PushoutCocone (catPunctScalar parameter)
      (CommRingCat.ofHom (Polynomial.evalRingHom c))) : IsUnit (gCurveOf s (cut c)) := by
    have hcond : s.inl.hom.comp (punctScalar parameter) =
        s.inr.hom.comp (Polynomial.evalRingHom c) := by
      have h := congrArg CommRingCat.Hom.hom s.condition
      simpa [catPunctScalar] using h
    have hgcut : gCurveOf s (cut c) =
        s.inl.hom (algebraMap (CurveRing (0 : BaseRing)) (Punctured parameter) (cut parameter)) := by
      simp only [cut, map_sub, map_one, map_mul, gCurveOf, liftCurveRing_scalar, liftCurveRing_cx]
      have hX : s.inr.hom c = s.inl.hom (punctScalar parameter parameter) := by
        have h := RingHom.congr_fun hcond parameter
        simpa [parameter] using h.symm
      rw [hX]
      rfl
    rw [hgcut]
    exact (IsLocalization.Away.algebraMap_isUnit (cut parameter)).map s.inl.hom
  let descOf (s : PushoutCocone (catPunctScalar parameter)
      (CommRingCat.ofHom (Polynomial.evalRingHom c))) :
      CommRingCat.of (Punctured c) ⟶ s.pt :=
    CommRingCat.ofHom (IsLocalization.Away.lift (cut c) (hunitOf s))
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw descOf ?_ ?_ ?_⟩⟩
  · intro s
    rw [← CommRingCat.ofHom_comp]
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (cut parameter))
    apply curveRing_hom_ext
    · intro p
      have hcond := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) p
      change IsLocalization.Away.lift (cut c) (hunitOf s)
          (baseChangePunct c (algebraMap _ _ (scalar 0 p))) =
        s.inl.hom (algebraMap _ _ (scalar 0 p))
      rw [baseChangePunct, IsLocalization.Away.lift_eq]
      simp only [RingHom.comp_apply, baseChangeNode, liftCurveRing_scalar,
        IsLocalization.Away.lift_eq, gCurveOf]
      simpa [catPunctScalar, punctScalar] using hcond.symm
    · change IsLocalization.Away.lift (cut c) (hunitOf s)
          (baseChangePunct c (algebraMap _ _ (cx 0))) =
        s.inl.hom (algebraMap _ _ (cx 0))
      rw [baseChangePunct, IsLocalization.Away.lift_eq]
      simp [baseChangeNode, gCurveOf]
    · change IsLocalization.Away.lift (cut c) (hunitOf s)
          (baseChangePunct c (algebraMap _ _ (cy 0))) =
        s.inl.hom (algebraMap _ _ (cy 0))
      rw [baseChangePunct, IsLocalization.Away.lift_eq]
      simp [baseChangeNode, gCurveOf]
  · intro s
    rw [← CommRingCat.ofHom_comp]
    apply CommRingCat.hom_ext
    refine RingHom.ext fun z => ?_
    change IsLocalization.Away.lift (cut c) (hunitOf s) (algebraMap _ _ (scalar 0 z)) = s.inr.hom z
    rw [IsLocalization.Away.lift_eq]
    simp [gCurveOf]
  · intro s m hm1 hm2
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (cut c))
    apply curveRing_hom_ext
    · intro z
      have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm2) z
      change m.hom (algebraMap _ _ (scalar 0 z)) =
        IsLocalization.Away.lift (cut c) (hunitOf s) (algebraMap _ _ (scalar 0 z))
      rw [IsLocalization.Away.lift_eq]
      simpa [catPunctScalar, punctScalar, gCurveOf] using h2
    · have h1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm1)
        (algebraMap (CurveRing (0 : BaseRing)) (Punctured parameter) (cx 0))
      change m.hom (algebraMap _ _ (cx 0)) =
        IsLocalization.Away.lift (cut c) (hunitOf s) (algebraMap _ _ (cx 0))
      rw [IsLocalization.Away.lift_eq]
      have hbc : baseChangePunct c
          (algebraMap (CurveRing (0 : BaseRing)) (Punctured parameter) (cx 0)) =
          algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cx 0) := by
        rw [baseChangePunct, IsLocalization.Away.lift_eq]
        simp [baseChangeNode]
      simpa [hbc, gCurveOf] using h1
    · have h1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm1)
        (algebraMap (CurveRing (0 : BaseRing)) (Punctured parameter) (cy 0))
      change m.hom (algebraMap _ _ (cy 0)) =
        IsLocalization.Away.lift (cut c) (hunitOf s) (algebraMap _ _ (cy 0))
      rw [IsLocalization.Away.lift_eq]
      have hbc : baseChangePunct c
          (algebraMap (CurveRing (0 : BaseRing)) (Punctured parameter) (cy 0)) =
          algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cy 0) := by
        rw [baseChangePunct, IsLocalization.Away.lift_eq]
        simp [baseChangeNode]
      simpa [hbc, gCurveOf] using h1

noncomputable def baseChangeStandard (ψ : BaseRing →+* ℂ) :
    CurveRing parameter →+* CurveRing (ψ parameter) :=
  liftCurveRing ((scalar (ψ parameter)).comp ψ) (cx (ψ parameter)) (cy (ψ parameter))
    (by simp [cx_mul_cy])

lemma isPushout_standard (ψ : BaseRing →+* ℂ) :
    IsPushout
      (catScalar parameter)
      (CommRingCat.ofHom ψ)
      (CommRingCat.ofHom (baseChangeStandard ψ))
      (catScalar (ψ parameter)) := by
  have hw : catScalar parameter ≫ CommRingCat.ofHom (baseChangeStandard ψ) =
      CommRingCat.ofHom ψ ≫ catScalar (ψ parameter) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1
    exact RingHom.ext fun p => by simp [baseChangeStandard]
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw ?_ ?_ ?_ ?_⟩⟩
  · intro s
    let α : CurveRing parameter →+* s.pt := s.inl.hom
    let β : ℂ →+* s.pt := s.inr.hom
    have hcond : α.comp (scalar parameter) = β.comp ψ := by
      have h := congrArg CommRingCat.Hom.hom s.condition
      simpa [α, β, catScalar] using h
    exact CommRingCat.ofHom (liftCurveRing β (α (cx parameter)) (α (cy parameter)) (by
      rw [← map_mul, cx_mul_cy]
      exact RingHom.congr_fun hcond parameter))
  · intro s
    apply CommRingCat.hom_ext
    apply curveRing_hom_ext
    · intro p
      have hcond := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) p
      simpa [baseChangeStandard, catScalar] using hcond.symm
    · simp [baseChangeStandard]
    · simp [baseChangeStandard]
  · intro s
    apply CommRingCat.hom_ext
    ext z
    simp [catScalar]
  · intro s m hm1 hm2
    apply CommRingCat.hom_ext
    apply curveRing_hom_ext
    · intro z
      have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm2) z
      simpa [catScalar] using h2
    · have h1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm1) (cx parameter)
      simpa [baseChangeStandard] using h1
    · have h1 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hm1) (cy parameter)
      simpa [baseChangeStandard] using h1

noncomputable def puncturedZeroRingEquiv : Punctured (0 : ℂ) ≃+* CurveRing (0 : ℂ) := by
  have hcut : cut (0 : ℂ) = 1 := by simp [cut]
  have hunit : IsUnit (RingHom.id (CurveRing (0 : ℂ)) (cut (0 : ℂ))) := by
    rw [hcut]; exact isUnit_one
  let g : Punctured (0 : ℂ) →+* CurveRing (0 : ℂ) :=
    IsLocalization.Away.lift (cut (0 : ℂ)) hunit
  have hlift : ∀ z : CurveRing (0 : ℂ),
      g (algebraMap (CurveRing (0 : ℂ)) (Punctured (0 : ℂ)) z) = z :=
    fun z => IsLocalization.Away.lift_eq (cut (0 : ℂ)) hunit z
  refine RingEquiv.ofRingHom g (algebraMap (CurveRing (0 : ℂ)) (Punctured (0 : ℂ))) ?_ ?_
  · exact RingHom.ext fun z => hlift z
  · apply IsLocalization.ringHom_ext (Submonoid.powers (cut (0 : ℂ)))
    exact RingHom.ext fun z => by
      change algebraMap _ _ (g (algebraMap _ _ z)) = algebraMap _ _ z
      rw [hlift]

lemma origin_fibre_iso : Nonempty (pullback exampleFamily originMap ≅ zeroNode) := by
  have hpb := AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_punct 0)
  have h1 : pullback exampleFamily originMap ≅ Spec (CommRingCat.of (Punctured (0 : ℂ))) :=
    hpb.isoPullback.symm
  have h2 : Spec (CommRingCat.of (Punctured (0 : ℂ))) ≅ zeroNode :=
    Scheme.Spec.mapIso puncturedZeroRingEquiv.symm.toCommRingCatIso.op
  exact ⟨h1 ≪≫ h2⟩

end PushoutSquares

section NonIsomorphicFibres

lemma punctured_cx_ne_zero (c : ℂ) :
    algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cx 0) ≠ 0 := by
  intro h
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (cut c))] at h
  rcases h with ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
  have hpx := congrArg projX hk
  simp only [map_mul, map_pow, map_zero, cut, map_sub, map_one, projX,
    liftCurveRing_scalar, liftCurveRing_cx] at hpx
  have h1 : (1 - Polynomial.C c * Polynomial.X : Polynomial ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℂ => p.coeff 0) h0
    simp at this
  have hX : (Polynomial.X : Polynomial ℂ) ≠ 0 := Polynomial.X_ne_zero
  exact mul_ne_zero (pow_ne_zero k h1) hX hpx

lemma punctured_cy_ne_zero (c : ℂ) :
    algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cy 0) ≠ 0 := by
  intro h
  rw [IsLocalization.map_eq_zero_iff (Submonoid.powers (cut c))] at h
  rcases h with ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩
  have hpy := congrArg projY hk
  simp only [map_mul, map_pow, map_zero, cut, map_sub, map_one, projY,
    liftCurveRing_scalar, liftCurveRing_cx, liftCurveRing_cy, mul_zero, sub_zero,
    one_pow, one_mul] at hpy
  exact Polynomial.X_ne_zero hpy

noncomputable def curveRingNonzeroEquiv {a : ℂ} (ha : a ≠ 0) :
    CurveRing a ≃+* Localization.Away (Polynomial.X : Polynomial ℂ) := by
  let L := Localization.Away (Polynomial.X : Polynomial ℂ)
  let xL : L := algebraMap (Polynomial ℂ) L Polynomial.X
  let invX : L := IsLocalization.Away.invSelf (S := L) (Polynomial.X : Polynomial ℂ)
  have hxinv : xL * invX = 1 :=
    IsLocalization.Away.mul_invSelf (S := L) (Polynomial.X : Polynomial ℂ)
  let f : CurveRing a →+* L :=
    liftCurveRing ((algebraMap (Polynomial ℂ) L).comp Polynomial.C) xL
      (algebraMap (Polynomial ℂ) L (Polynomial.C a) * invX)
      (by
        rw [← mul_assoc, mul_comm xL (algebraMap (Polynomial ℂ) L (Polynomial.C a)),
          mul_assoc, hxinv, mul_one]
        rfl)
  let g0 : Polynomial ℂ →+* CurveRing a := Polynomial.eval₂RingHom (scalar a) (cx a)
  have hux : IsUnit (g0 Polynomial.X) := by
    refine isUnit_iff_exists_inv.mpr ⟨scalar a a⁻¹ * cy a, ?_⟩
    simp only [g0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [mul_comm (scalar a a⁻¹) (cy a), ← mul_assoc, cx_mul_cy, ← map_mul,
      mul_inv_cancel₀ ha, map_one]
  let g : L →+* CurveRing a := IsLocalization.Away.lift (Polynomial.X : Polynomial ℂ) hux
  have hlift : ∀ p : Polynomial ℂ, g (algebraMap (Polynomial ℂ) L p) = g0 p :=
    fun p => IsLocalization.Away.lift_eq (Polynomial.X : Polynomial ℂ) hux p
  refine RingEquiv.ofRingHom f g ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℂ))
    ext
    · change f (g (algebraMap (Polynomial ℂ) L (Polynomial.C _))) =
        algebraMap (Polynomial ℂ) L (Polynomial.C _)
      rw [hlift]
      simp [g0, f]
    · change f (g (algebraMap (Polynomial ℂ) L Polynomial.X)) =
        algebraMap (Polynomial ℂ) L Polynomial.X
      rw [hlift]
      simp [g0, f, xL]
  · apply curveRing_hom_ext
    · intro z
      change g (f (scalar a z)) = scalar a z
      simp only [f, liftCurveRing_scalar, RingHom.comp_apply]
      rw [hlift]
      simp [g0]
    · change g (f (cx a)) = cx a
      simp only [f, liftCurveRing_cx, xL]
      rw [hlift]
      simp [g0]
    · change g (f (cy a)) = cy a
      have hmul : cx a * g (f (cy a)) = cx a * cy a := by
        have hcx : cx a = g xL := by
          rw [hlift]
          simp [g0]
        conv_lhs => rw [hcx]
        rw [← map_mul, show xL * f (cy a) = algebraMap (Polynomial ℂ) L (Polynomial.C a) by
          simp only [f, liftCurveRing_cy]
          rw [← mul_assoc, mul_comm xL, mul_assoc, hxinv, mul_one]]
        rw [hlift]
        simp [g0, cx_mul_cy]
      have hmul' := congrArg (fun t => (scalar a a⁻¹ * cy a) * t) hmul
      have hinv : (scalar a a⁻¹ * cy a) * cx a = 1 := by
        rw [mul_assoc, mul_comm (cy a) (cx a), cx_mul_cy, ← map_mul, inv_mul_cancel₀ ha, map_one]
      simpa [← mul_assoc, hinv] using hmul'

lemma not_ringEquiv_punctured_curveRing {c a : ℂ} (hc : c ≠ 0) :
    IsEmpty (Punctured c ≃+* CurveRing a) := by
  refine ⟨fun e => ?_⟩
  by_cases ha : a = 0
  · subst ha
    let u : Punctured c := algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cut c)
    have hu : IsUnit u := IsLocalization.Away.algebraMap_isUnit (cut c)
    have heu : IsUnit (e u) := hu.map e.toRingHom
    rcases curveRingZero_complex_unit (e u) heu with h1 | h2
    · have hu1 : u = 1 := e.injective (by simpa using h1)
      have hsub : algebraMap (CurveRing (0 : ℂ)) (Punctured c) (scalar 0 c * cx 0) = 0 := by
        have : u - 1 = 0 := sub_eq_zero.mpr hu1
        have hcut : cut c - 1 = -(scalar 0 c * cx 0) := by simp [cut]
        rw [show u - 1 = algebraMap _ _ (cut c - 1) by simp [u], hcut, map_neg, neg_eq_zero] at this
        exact this
      have hcx : algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cx 0) = 0 := by
        have := congrArg (fun t => algebraMap (CurveRing (0 : ℂ)) (Punctured c) (scalar 0 c⁻¹) * t) hsub
        rw [← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, mul_zero] at this
        exact this
      exact punctured_cx_ne_zero c hcx
    · have hu1 : IsUnit (u - 1) := by
        have h' : IsUnit (e (u - 1)) := by simpa using h2
        simpa using h'.map e.symm.toRingHom
      rcases hu1 with ⟨w, hw⟩
      have hmul : (u - 1) * algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cy 0) = 0 := by
        have hcut : cut c - 1 = -(scalar 0 c * cx 0) := by simp [cut]
        rw [show u - 1 = algebraMap _ _ (cut c - 1) by simp [u], hcut,
          ← map_mul, neg_mul, mul_assoc, cx_mul_cy, map_zero, mul_zero, neg_zero, map_zero]
      have hcy : algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cy 0) = 0 := by
        have := congrArg (fun t => (↑w⁻¹ : Punctured c) * t) hmul
        rw [← mul_assoc, ← hw, Units.inv_mul, one_mul, mul_zero] at this
        exact this
      exact punctured_cy_ne_zero c hcy
  · let e' : Punctured c ≃+* Localization.Away (Polynomial.X : Polynomial ℂ) :=
      e.trans (curveRingNonzeroEquiv ha)
    haveI : IsDomain (Localization.Away (Polynomial.X : Polynomial ℂ)) :=
      IsLocalization.isDomain_of_le_nonZeroDivisors
        (M := Submonoid.powers (Polynomial.X : Polynomial ℂ))
        (S := Localization.Away (Polynomial.X : Polynomial ℂ)) (by
          rintro _ ⟨k, rfl⟩
          exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k Polynomial.X_ne_zero))
    have hprod :
        e' (algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cx 0)) *
        e' (algebraMap (CurveRing (0 : ℂ)) (Punctured c) (cy 0)) = 0 := by
      rw [← map_mul, ← map_mul, cx_mul_cy, map_zero, map_zero, map_zero]
    rcases mul_eq_zero.mp hprod with hx | hy
    · exact punctured_cx_ne_zero c (e'.injective (by simpa using hx))
    · exact punctured_cy_ne_zero c (e'.injective (by simpa using hy))

end NonIsomorphicFibres

section NoPullback

lemma exists_nonzero_point_in_open (U : Line.Opens) (hne : ∃ p : Line, p ∈ U) :
    ∃ c : ℂ, c ≠ 0 ∧
      Set.range (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c)) : Point ⟶ Line) ⊆
        Set.range U.ι := by
  rcases hne with ⟨p, hp⟩
  have hbasis := PrimeSpectrum.isBasis_basic_opens (R := BaseRing)
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd] at hbasis
  rcases hbasis hp with ⟨_, ⟨g, rfl⟩, hpg, hgU⟩
  have hg0 : g ≠ 0 := by
    intro h0
    subst h0
    exact (PrimeSpectrum.mem_basicOpen (R := BaseRing) (0 : BaseRing) p).mp hpg (Ideal.zero_mem _)
  let S : Finset ℂ := insert 0 g.roots.toFinset
  obtain ⟨c, hcS⟩ := Infinite.exists_notMem_finset S
  have hc0 : c ≠ 0 := fun h => hcS (Finset.mem_insert.mpr (Or.inl h))
  have hgc : g.eval c ≠ 0 := by
    intro h0
    apply hcS
    exact Finset.mem_insert.mpr (Or.inr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hg0).mpr h0)))
  refine ⟨c, hc0, ?_⟩
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  apply hgU
  change PrimeSpectrum.comap (Polynomial.evalRingHom c) (x : PrimeSpectrum ℂ) ∈
    PrimeSpectrum.basicOpen g
  rw [PrimeSpectrum.mem_basicOpen]
  intro hgmem
  have hxbot : (x : PrimeSpectrum ℂ).asIdeal = ⊥ := by
    rcases Ideal.eq_bot_or_top (x : PrimeSpectrum ℂ).asIdeal with h | h
    · exact h
    · exact absurd h (x : PrimeSpectrum ℂ).isPrime.ne_top
  have heval_mem : Polynomial.eval c g ∈ (x : PrimeSpectrum ℂ).asIdeal := hgmem
  rw [hxbot, Ideal.mem_bot] at heval_mem
  exact hgc heval_mem

lemma no_pullback_from_standard (U : Line.Opens) (hne : ∃ p : Line, p ∈ U)
    (f : U.toScheme ⟶ Line)
    (h : pullback exampleFamily U.ι ⟶ Spec (CommRingCat.of (CurveRing parameter)))
    (hpb : IsPullback h (pullback.snd exampleFamily U.ι) standardFamily f) : False := by
  rcases exists_nonzero_point_in_open U hne with ⟨c, hc0, hrange⟩
  let pt : Point ⟶ Line := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))
  let i : Point ⟶ U.toScheme := IsOpenImmersion.lift U.ι pt hrange
  have hi : i ≫ U.ι = pt := IsOpenImmersion.lift_fac U.ι pt hrange
  let q : Point ⟶ Line := i ≫ f
  obtain ⟨ψ_cat, hψ⟩ := Spec.map_surjective q
  let ψ : BaseRing →+* ℂ := ψ_cat.hom
  have hq : q = Spec.map (CommRingCat.ofHom ψ) := hψ.symm
  have hpb_i := IsPullback.of_hasPullback (pullback.snd exampleFamily U.ι) i
  have hpb_ex_U := IsPullback.of_hasPullback exampleFamily U.ι
  have hpb_ex : IsPullback
      (pullback.fst (pullback.snd exampleFamily U.ι) i ≫ pullback.fst exampleFamily U.ι)
      (pullback.snd (pullback.snd exampleFamily U.ι) i)
      exampleFamily pt := by
    rw [← hi]
    exact hpb_i.paste_horiz hpb_ex_U
  have hpb_st : IsPullback
      (pullback.fst (pullback.snd exampleFamily U.ι) i ≫ h)
      (pullback.snd (pullback.snd exampleFamily U.ι) i)
      standardFamily (Spec.map (CommRingCat.ofHom ψ)) := by
    rw [← hq]
    exact hpb_i.paste_horiz hpb
  have hpb_punct := AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_punct c)
  have hpb_std := AlgebraicGeometry.isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_standard ψ)
  have iso1 : Spec (CommRingCat.of (Punctured c)) ≅ pullback (pullback.snd exampleFamily U.ι) i :=
    hpb_punct.isoIsPullback _ _ hpb_ex
  have iso2 : pullback (pullback.snd exampleFamily U.ι) i ≅
      Spec (CommRingCat.of (CurveRing (ψ parameter))) :=
    hpb_st.isoIsPullback _ _ hpb_std
  have isoSpec : Spec (CommRingCat.of (Punctured c)) ≅
      Spec (CommRingCat.of (CurveRing (ψ parameter))) := iso1 ≪≫ iso2
  have isoOp : Opposite.op (CommRingCat.of (Punctured c)) ≅
      Opposite.op (CommRingCat.of (CurveRing (ψ parameter))) :=
    Scheme.Spec.preimageIso isoSpec
  have isoRing : CommRingCat.of (CurveRing (ψ parameter)) ≅ CommRingCat.of (Punctured c) :=
    isoOp.unop
  let e : Punctured c ≃+* CurveRing (ψ parameter) :=
    isoRing.commRingCatIsoToRingEquiv.symm
  exact (not_ringEquiv_punctured_curveRing hc0).false e

end NoPullback

end OMA.P_mo_37521

theorem OMA.solution : type_of% @OMA.S_mo_37521.main :=
  ⟨OMA.P_mo_37521.flat_exampleFamily,
   OMA.P_mo_37521.surjective_exampleFamily,
   OMA.P_mo_37521.origin_fibre_iso,
   OMA.P_mo_37521.no_pullback_from_standard⟩
