import OMAStatements.S_mo_303921

open OMA.S_mo_303921 Polynomial TrivSqZeroExt

private theorem hasse_id {A : Type*} [CommRing A] (b : A) (h : (2 : A) = 0) :
    displayHasse b = (1-b)*scale b := by
  calc
    _ = (1-b)*scale b + 2*(b^7+b^5+b^4+b^2+b) := by unfold displayHasse cubic scale; ring
    _ = _ := by rw [h, zero_mul, add_zero]

private theorem compatible {A B : Type} [CommRing A] [CommRing B] (g : A →+* B)
    {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow (twoIdeal B) hmn).comp (completedStage g n) =
      completedStage g m := by
  apply RingHom.ext
  intro x
  induction x using AdicCompletion.induction_on with
  | h a =>
    simp only [RingHom.comp_apply, completedStage, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AdicCompletion.evalₐ_mk, atTwoStage,
      Ideal.quotientMap_mk]
    change Ideal.Quotient.mk _ (g (a.val n)) = Ideal.Quotient.mk _ (g (a.val m))
    have h := a.property hmn
    rw [SModEq.sub_mem] at h
    have h' : Ideal.Quotient.mk ((twoIdeal A)^m) (a.val n) =
        Ideal.Quotient.mk ((twoIdeal A)^m) (a.val m) := by
      apply (Ideal.Quotient.eq).2
      simpa [smul_eq_mul] using (Submodule.neg_mem _ h)
    exact congrArg (atTwoStage g m) h'

private abbrev K := AlgebraicClosure (ZMod 2)
private abbrev D := TrivSqZeroExt K K
private abbrev CA := AdicCompletion (twoIdeal IntegralPolynomial) IntegralPolynomial
private abbrev CB := AdicCompletion (twoIdeal IntegralChart) IntegralChart

private theorem twoK : (2 : K) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap (ZMod 2) K) h

private theorem den_unit (b : D) (a : K) (hb : b.fst = a) (ha : cubic a = 0) :
    IsUnit ((eval₂RingHom (Int.castRingHom D) b) integralDenominator) := by
  have h0 : a ≠ 0 := by intro h; simp [cubic, h] at ha
  have hq : a^2 - 11*a - 1 ≠ 0 := by
    intro h
    have h' : a^2+a+1 = 0 := by
      linear_combination h + (6*a+1)*twoK
    have hs : a^2 = 1 := by
      unfold cubic at ha
      linear_combination a*h' - ha
    have hz : a = 0 := by linear_combination h' - hs - twoK
    exact h0 hz
  have hs : scale a ≠ 0 := by
    have h := hasse_id a twoK
    rw [displayHasse, ha, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at h
    intro hs
    rw [hs, mul_zero] at h
    exact one_ne_zero h
  rw [isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
  change ((fstHom K K K).toRingHom ((eval₂RingHom (Int.castRingHom D) b) integralDenominator)) ≠ 0
  simp only [integralDenominator, disc, scale, map_mul, map_pow, map_sub, map_add,
    map_one, map_ofNat, coe_eval₂RingHom, eval₂_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    fstHom_apply, hb]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) hq) hs

private theorem hasse_at (b : D) (a : K) (hb : b.fst = a) (ha : cubic a = 0) :
    displayHasse b = 1 := by
  have hc : (cubic b).fst = 0 := by
    change (fstHom K K K) (cubic b) = 0
    simpa only [cubic, map_add, map_pow, map_one, fstHom_apply, hb] using ha
  have hsq : cubic b ^ 2 = 0 := by
    ext <;> simp [pow_two, fst_mul, DualNumber.snd_mul, hc]
  simp [displayHasse, hsq]

private noncomputable def chartMap (b : D) (h : IsUnit ((eval₂RingHom (Int.castRingHom D) b) integralDenominator)) :
    IntegralChart →+* D := IsLocalization.Away.lift integralDenominator h

private theorem twoD : (2 : D) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (inlHom K K) twoK

private noncomputable def quotientAt (g : IntegralChart →+* D) :
    IntegralChart ⧸ (twoIdeal IntegralChart)^1 →+* D :=
  Ideal.Quotient.lift _ g (by
    rw [pow_one, twoIdeal]
    change Ideal.span _ ≤ RingHom.ker g
    rw [Ideal.span_le]
    rw [Set.singleton_subset_iff]
    change g 2 = 0
    rw [map_ofNat, twoD])

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_303921.main := by
  have hp : (2 : P) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C : ZMod 2 →+* P) (by decide : (2 : ZMod 2) = 0)
  refine ⟨hasse_id X hp, ?_, ?_, ?_, ?_⟩
  · let f : CA →+* CB := AdicCompletion.liftRingHom _ (completedStage integralCoordinate)
        (compatible integralCoordinate)
    have hf : ∀ n x, AdicCompletion.evalₐ (twoIdeal IntegralChart) n (f x) =
        completedStage integralCoordinate n x := fun n x => AdicCompletion.evalₐ_liftRingHom _ _ _ n x
    refine ⟨f, hf, ?_⟩
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (cubic (X : Polynomial K)) (by
      have h : (3 : WithBot ℕ) ≤ (cubic (X : Polynomial K)).degree :=
        le_degree_of_ne_zero (by simp [cubic, coeff_add, coeff_X_pow, coeff_X, coeff_one])
      exact fun he => by rw [he] at h; norm_num at h)
    have ha' : cubic a = 0 := by simpa [IsRoot, cubic] using ha
    let b₀ : D := ⟨a, 0⟩
    let b₁ : D := ⟨a, 1⟩
    let g₀ := chartMap b₀ (den_unit b₀ a rfl ha')
    let g₁ := chartMap b₁ (den_unit b₁ a rfl ha')
    let l₀ := (quotientAt g₀).comp (AdicCompletion.evalₐ (twoIdeal IntegralChart) 1).toRingHom
    let l₁ := (quotientAt g₁).comp (AdicCompletion.evalₐ (twoIdeal IntegralChart) 1).toRingHom
    have hg (b : D) (h : IsUnit ((eval₂RingHom (Int.castRingHom D) b) integralDenominator)) (p : IntegralPolynomial) :
        chartMap b h (algebraMap IntegralPolynomial IntegralChart p) = eval₂RingHom (Int.castRingHom D) b p :=
      IsLocalization.Away.lift_eq _ _ _
    have he : g₀.comp integralCoordinate = g₁.comp integralCoordinate := by
      apply Polynomial.ringHom_ext
      · intro z
        simp [integralCoordinate, g₀, g₁, hg]
      · change g₀ ((algebraMap IntegralPolynomial IntegralChart) ((eval₂RingHom C (displayHasse X)) X)) =
          g₁ ((algebraMap IntegralPolynomial IntegralChart) ((eval₂RingHom C (displayHasse X)) X))
        simp only [coe_eval₂RingHom, eval₂_X]
        dsimp only [g₀, g₁]
        rw [hg, hg]
        simp only [displayHasse, cubic, map_add, map_mul, map_pow, map_one, coe_eval₂RingHom, eval₂_X]
        change displayHasse b₀ = displayHasse b₁
        rw [hasse_at b₀ a rfl ha', hasse_at b₁ a rfl ha']
    have hl : ∀ x, l₀ (f x) = l₁ (f x) := by
      intro x
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (twoIdeal IntegralPolynomial) 1 x)
      simpa [l₀, l₁, hf, completedStage, ← hp, atTwoStage, quotientAt] using RingHom.congr_fun he p
    have hfst : (fstHom K K K).toRingHom.comp g₀ = (fstHom K K K).toRingHom.comp g₁ := by
      apply IsLocalization.ringHom_ext (Submonoid.powers integralDenominator)
      apply Polynomial.ringHom_ext
      · intro z
        simp [g₀, g₁, hg]
      · change (g₀ (algebraMap IntegralPolynomial IntegralChart X)).fst =
          (g₁ (algebraMap IntegralPolynomial IntegralChart X)).fst
        dsimp only [g₀, g₁]
        rw [hg, hg]
        simp only [coe_eval₂RingHom, eval₂_X]
        rfl
    intro h
    letI : Algebra f.range CB := f.range.subtype.toAlgebra
    letI : Algebra f.range D := (l₀.comp f.range.subtype).toAlgebra
    letI : Algebra.FormallyUnramified f.range CB := h
    let u : CB →ₐ[f.range] D := { l₀ with commutes' := fun _ => rfl }
    have hv (y : f.range) : l₁ y.val = l₀ y.val := by
      obtain ⟨x, hx⟩ := y.property
      change f x = y.val at hx
      rw [← hx]
      exact (hl x).symm
    let v : CB →ₐ[f.range] D := ⟨l₁, hv⟩
    have huv := Algebra.FormallyUnramified.ext' (fstHom K K K).toRingHom
      (show IsNilpotent (RingHom.ker (fstHom K K K).toRingHom) from ⟨2, kerIdeal_sq K K⟩)
      (g₁ := u) (g₂ := v) (by
        intro x
        obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (twoIdeal IntegralChart) 1 x)
        simpa [u, v, l₀, l₁, ← hp, quotientAt] using RingHom.congr_fun hfst p)
    have hn := AlgHom.congr_fun huv (AdicCompletion.of _ IntegralChart (algebraMap IntegralPolynomial IntegralChart X))
    have hb : b₀ = b₁ := by
      change l₀ (AdicCompletion.of _ IntegralChart (algebraMap IntegralPolynomial IntegralChart X)) =
        l₁ (AdicCompletion.of _ IntegralChart (algebraMap IntegralPolynomial IntegralChart X)) at hn
      change quotientAt g₀ (AdicCompletion.evalₐ (twoIdeal IntegralChart) 1
        (AdicCompletion.of _ IntegralChart (algebraMap IntegralPolynomial IntegralChart X))) =
        quotientAt g₁ (AdicCompletion.evalₐ (twoIdeal IntegralChart) 1
        (AdicCompletion.of _ IntegralChart (algebraMap IntegralPolynomial IntegralChart X))) at hn
      rw [AdicCompletion.evalₐ_of] at hn
      change g₀ (algebraMap IntegralPolynomial IntegralChart X) =
        g₁ (algebraMap IntegralPolynomial IntegralChart X) at hn
      dsimp only [g₀, g₁] at hn
      rw [hg, hg] at hn
      simpa only [coe_eval₂RingHom, eval₂_X] using hn
    exact zero_ne_one (congrArg TrivSqZeroExt.snd hb)
  · norm_num [denominator, disc, scale] <;> decide
  · norm_num [displayHasse, cubic] <;> decide
  · rw [displayHasse, derivative_add, derivative_one, zero_add, derivative_mul, derivative_X, one_mul,
      derivative_pow]
    norm_num [cubic] <;> decide
