import OMAStatements.S_mo_241808

open Polynomial

namespace OMA.MO241808

abbrev k : Type := SeparableClosure (RatFunc (ZMod 3))

instance : CharP k 3 :=
  charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod 3)) k).injective 3

noncomputable def t : k := algebraMap (RatFunc (ZMod 3)) k RatFunc.X

lemma ratfunc_X_not_cube (r : RatFunc (ZMod 3)) : r ^ 3 ≠ RatFunc.X := by
  intro h
  have hr : r ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using h.symm)
  have := congrArg RatFunc.intDegree h
  rw [pow_succ, pow_succ, pow_one, RatFunc.intDegree_mul (mul_ne_zero hr hr) hr,
    RatFunc.intDegree_mul hr hr, RatFunc.intDegree_X] at this
  omega

lemma t_not_cube (r : k) : r ^ 3 ≠ t := by
  intro h
  have hpi : IsPurelyInseparable (RatFunc (ZMod 3)) (IntermediateField.adjoin (RatFunc (ZMod 3)) {r}) := by
    rw [IntermediateField.isPurelyInseparable_adjoin_simple_iff_pow_mem (F := RatFunc (ZMod 3)) (E := k) (q := 3)]
    exact ⟨1, ⟨RatFunc.X, by simp only [t] at h; simp [h]⟩⟩
  have hsurj := IsPurelyInseparable.surjective_algebraMap_of_isSeparable (RatFunc (ZMod 3))
    (IntermediateField.adjoin (RatFunc (ZMod 3)) {r})
  obtain ⟨s, hs⟩ := hsurj ⟨r, IntermediateField.mem_adjoin_simple_self _ r⟩
  have hs' : algebraMap (RatFunc (ZMod 3)) k s = r := congrArg Subtype.val hs
  apply ratfunc_X_not_cube s
  apply (algebraMap (RatFunc (ZMod 3)) k).injective
  rw [map_pow, hs', h, t]

noncomputable def fpoly : k[X] := X ^ 3 - C t

lemma fpoly_natDegree : fpoly.natDegree = 3 := by
  unfold fpoly; compute_degree!

lemma fpoly_irred : Irreducible fpoly := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [fpoly_natDegree]; decide
  · intro x hx
    apply t_not_cube x
    simpa [fpoly, sub_eq_zero] using hx

instance : Fact (Irreducible fpoly) := ⟨fpoly_irred⟩

abbrev F : Type := AdjoinRoot fpoly

noncomputable def τ : F := AdjoinRoot.root fpoly

lemma derivative_fpoly : derivative fpoly = 0 := by
  rw [fpoly, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
  rw [show ((3:ℕ):k) = 0 from CharP.cast_eq_zero k 3]
  simp

lemma hd_aux : ∀ x : k[X], (Ideal.Quotient.mkₐ k (Ideal.span {fpoly}) : k[X] →ₐ[k] F) x = 0 →
    (Ideal.Quotient.mkₐ k (Ideal.span {fpoly}) : k[X] →ₐ[k] F)
      ((Polynomial.derivative' : Derivation k k[X] k[X]) x) = 0 := by
  intro x hx
  change AdjoinRoot.mk fpoly x = 0 at hx
  change AdjoinRoot.mk fpoly _ = 0
  rw [AdjoinRoot.mk_eq_zero] at hx ⊢
  obtain ⟨q, rfl⟩ := hx
  show fpoly ∣ derivative (fpoly * q)
  rw [derivative_mul, derivative_fpoly, zero_mul, zero_add]
  exact dvd_mul_right _ _

noncomputable def dF : Derivation k F F :=
  Derivation.liftOfSurjective (f := (Ideal.Quotient.mkₐ k (Ideal.span {fpoly}) : k[X] →ₐ[k] F))
    (Ideal.Quotient.mkₐ_surjective k _) hd_aux

lemma dF_mk (p : k[X]) : dF (AdjoinRoot.mk fpoly p) = AdjoinRoot.mk fpoly (derivative p) :=
  Derivation.liftOfSurjective_apply (f := (Ideal.Quotient.mkₐ k (Ideal.span {fpoly}) : k[X] →ₐ[k] F))
    (Ideal.Quotient.mkₐ_surjective k _) hd_aux p

lemma dF_τ : dF τ = 1 := by
  have := dF_mk X
  rw [AdjoinRoot.mk_X, derivative_X, map_one] at this
  exact this

lemma dF_algebraMap (c : k) : dF (algebraMap k F c) = 0 := dF.map_algebraMap c

/-- the derivation δ = X • (∂ on coefficients) + d/dX on F[X] -/
instance : LinearMap.CompatibleSMul F[X] F[X] k F := LinearMap.IsScalarTower.compatibleSMul

noncomputable def δ : Derivation k F[X] F[X] :=
  (X : F[X]) • ((PolynomialModule.equivPolynomialSelf (R := F)).toLinearMap.compDer dF.mapCoeffs)
    + (Polynomial.derivative' : Derivation F F[X] F[X]).restrictScalars k

lemma δ_apply (p : F[X]) : δ p = X * PolynomialModule.equivPolynomialSelf (dF.mapCoeffs p)
    + derivative p := rfl

lemma δ_C (c : F) : δ (C c) = X * C (dF c) := by
  rw [δ_apply, Derivation.mapCoeffs_C, PolynomialModule.equivPolynomialSelf_apply_eq,
    PolynomialModule.equivPolynomial_single, derivative_C, add_zero]
  rfl

lemma δ_X : δ X = 1 := by
  rw [δ_apply, Derivation.mapCoeffs_X, map_zero, mul_zero, derivative_X, zero_add]

instance : CharP F 3 :=
  charP_of_injective_algebraMap (algebraMap k F).injective 3

lemma three_eq_zero_F : (3 : F[X]) = 0 := by
  have : ((3 : ℕ) : F[X]) = 0 := by
    rw [← map_natCast C, CharP.cast_eq_zero, map_zero]
  simpa using this

lemma τ_cube : τ ^ 3 = algebraMap k F t := by
  have h2 : AdjoinRoot.mk fpoly (X ^ 3 - C t) = 0 := AdjoinRoot.mk_self
  rw [map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at h2
  rw [AdjoinRoot.algebraMap_eq]
  exact h2

def Dsub : Subalgebra k F[X] where
  carrier := {p | δ p = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => δ.map_algebraMap c

abbrev D : Type := ↥Dsub

lemma mem_Dsub {p : F[X]} : p ∈ Dsub ↔ δ p = 0 := Iff.rfl

lemma xpoly_mem : (X ^ 2 + C τ : F[X]) ∈ Dsub := by
  rw [mem_Dsub, map_add, δ_C, dF_τ, Derivation.leibniz_pow, δ_X]
  have h3 := three_eq_zero_F
  simp only [map_one, mul_one, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  linear_combination X * h3

lemma ypoly_mem : (X ^ 3 : F[X]) ∈ Dsub := by
  rw [mem_Dsub, Derivation.leibniz_pow, δ_X]
  have h3 := three_eq_zero_F
  simp only [nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, mul_one]
  linear_combination X ^ 2 * h3

lemma Ck_mem (c : k) : (C (algebraMap k F c) : F[X]) ∈ Dsub := by
  rw [mem_Dsub, δ_C, dF_algebraMap, map_zero, mul_zero]

lemma Ccube_mem (c : F) : (C (c ^ 3) : F[X]) ∈ Dsub := by
  rw [mem_Dsub, δ_C, Derivation.leibniz_pow]
  have h3 : (3 : F) = 0 := by
    have : ((3 : ℕ) : F) = 0 := CharP.cast_eq_zero F 3
    simpa using this
  simp [h3]

lemma X_isIntegral : IsIntegral D (X : F[X]) := by
  refine ⟨Polynomial.X ^ 3 - Polynomial.C ⟨X ^ 3, ypoly_mem⟩, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  · simp [eval₂_sub]

lemma Ccube_isIntegral (c : F) : IsIntegral D (C c : F[X]) := by
  refine ⟨Polynomial.X ^ 3 - Polynomial.C ⟨C (c ^ 3), Ccube_mem c⟩, ?_, ?_⟩
  · exact Polynomial.monic_X_pow_sub_C _ (by norm_num)
  · simp [eval₂_sub]

instance isIntegral_D_FX : Algebra.IsIntegral D F[X] := by
  constructor
  intro p
  induction p using Polynomial.induction_on with
  | C a =>
    exact Ccube_isIntegral a
  | add p q hp hq => exact hp.add hq
  | monomial n a _ =>
    rw [pow_succ, ← mul_assoc]
    exact (by assumption : IsIntegral D (C a * X ^ n)).mul X_isIntegral

instance : Module.Finite k F := (AdjoinRoot.powerBasis fpoly_irred.ne_zero).finite

instance : Algebra.FiniteType k F[X] := Algebra.FiniteType.trans (S := F) inferInstance inferInstance

instance : Algebra.FiniteType D F[X] := Algebra.FiniteType.of_restrictScalars_finiteType k D F[X]

instance : Module.Finite D F[X] := Algebra.IsIntegral.finite

instance : Algebra.FiniteType k D := by
  constructor
  apply fg_of_fg_of_fg (A := k) (B := D) (C := F[X])
  · exact (inferInstance : Algebra.FiniteType k F[X]).out
  · exact (inferInstance : Module.Finite D F[X]).fg_top
  · exact Subtype.val_injective

instance : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D

instance : Ring.DimensionLEOne D := by
  constructor
  intro P hP hPp
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := F[X]) P (by
    intro z hz
    have : (z : F[X]) = 0 := hz
    rw [show z = 0 from Subtype.ext this]
    exact P.zero_mem)
  have hQne : Q ≠ ⊥ := by
    rintro rfl
    apply hP
    rw [← hQP]
    ext z
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    constructor
    · intro h; exact Subtype.ext h
    · rintro rfl; rfl
  have := hQ
  have hQm : Q.IsMaximal := IsPrime.to_maximal_ideal hQne
  rw [← hQP]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q

abbrev L : Type := RatFunc F
abbrev K : Type := FractionRing D

noncomputable instance instAlgDK : Algebra D K := inferInstance
noncomputable instance instSMulDK : SMul D K := Algebra.toSMul
noncomputable instance instSMulDL : SMul D L := Algebra.toSMul
lemma algDL_inj : Function.Injective (algebraMap D L) := by
  rw [IsScalarTower.algebraMap_eq D F[X] L]
  exact (IsFractionRing.injective F[X] L).comp Subtype.val_injective

noncomputable instance algKL : Algebra K L := (IsFractionRing.lift (A := D) (K := K) algDL_inj).toAlgebra
noncomputable instance instSMulKL : SMul K L := Algebra.toSMul

instance : IsScalarTower D K L :=
  IsScalarTower.of_algebraMap_eq (fun x => (IsFractionRing.lift_algebraMap (K := K) algDL_inj x).symm)

lemma δ_eq_zero_of_mul {p b : F[X]} (hb : b ∈ Dsub) (hb0 : b ≠ 0) (hpb : p * b ∈ Dsub) : p ∈ Dsub := by
  rw [mem_Dsub] at *
  rw [Derivation.leibniz, hb, smul_zero, zero_add, smul_eq_mul] at hpb
  exact (mul_eq_zero.mp hpb).resolve_left hb0

instance : IsDedekindDomain D := by
  rw [isDedekindDomain_iff D K]
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  intro x hx
  have hxL : IsIntegral D (algebraMap K L x) := hx.algebraMap
  have hxF : IsIntegral F[X] (algebraMap K L x) := hxL.tower_top
  obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff (R := F[X]) (K := L)).mp hxF
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) x
  have hb0 : (b : F[X]) ≠ 0 := by
    intro h
    exact nonZeroDivisors.coe_ne_zero ⟨b, hb⟩ (Subtype.ext h)
  have hpb : p * (b : F[X]) = (a : F[X]) := by
    apply IsFractionRing.injective F[X] L
    rw [map_mul, hp, map_div₀]
    have e1 : algebraMap K L (algebraMap D K b) = algebraMap F[X] L (b : F[X]) := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply D F[X] L]; rfl
    have e2 : algebraMap K L (algebraMap D K a) = algebraMap F[X] L (a : F[X]) := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply D F[X] L]; rfl
    rw [e1, e2]
    have : algebraMap F[X] L (b : F[X]) ≠ 0 := by
      intro h; exact hb0 ((IsFractionRing.injective F[X] L) (by rw [h, map_zero]))
    field_simp
  have hpD : p ∈ Dsub := δ_eq_zero_of_mul b.2 hb0 (hpb ▸ a.2)
  refine ⟨⟨p, hpD⟩, ?_⟩
  apply (algebraMap K L).injective
  rw [← hp, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply D F[X] L]
  rfl

instance : IsIntegralClosure F[X] D L := IsIntegralClosure.of_isIntegrallyClosedIn

noncomputable instance algDE : Algebra D (integralClosure D L) := (integralClosure D L).algebra
noncomputable instance modDE : Module D (integralClosure D L) := Algebra.toModule
noncomputable instance smulDE : SMul D (integralClosure D L) := Algebra.toSMul

instance icE : IsIntegralClosure (integralClosure D L) D L := integralClosure.isIntegralClosure D L

instance towDEL : IsScalarTower D (integralClosure D L) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
noncomputable def Eequiv : F[X] ≃ₐ[D] integralClosure D L :=
  IsIntegralClosure.equiv D F[X] L (integralClosure D L)

instance : IsPrincipalIdealRing (integralClosure D L) :=
  IsPrincipalIdealRing.of_surjective Eequiv.toRingEquiv.toRingHom Eequiv.surjective

lemma extHom_eq_one : ClassGroup.extendedHom D (integralClosure D L) = 1 :=
  ClassGroup.extendedHom_eq_one_of_forall_isPrincipal _ _ (fun _ => IsPrincipalIdealRing.principal _)

instance : Algebra.IsAlgebraic F[X] L := IsLocalization.isAlgebraic (R := F[X]) (S := L) (nonZeroDivisors F[X])

instance : Algebra.IsAlgebraic D L := Algebra.IsIntegral.trans_isAlgebraic D L (S := F[X])

instance : Algebra.IsAlgebraic K L :=
  Algebra.IsAlgebraic.extendScalars (R := D) (IsFractionRing.injective D K)

instance : IsLocalization (Algebra.algebraMapSubmonoid F[X] (nonZeroDivisors D)) L :=
  IsIntegralClosure.isLocalization D K L F[X]

instance : Module.Finite K L :=
  Module.Finite.of_isLocalization D F[X] (Rₚ := K) (Sₚ := L) (nonZeroDivisors D)

instance : Module.IsTorsionFree D (integralClosure D L) := inferInstance

instance : Infinite k :=
  Infinite.of_injective (fun p : (ZMod 3)[X] => algebraMap (RatFunc (ZMod 3)) k (algebraMap _ (RatFunc (ZMod 3)) p))
    ((algebraMap (RatFunc (ZMod 3)) k).injective.comp (IsFractionRing.injective (ZMod 3)[X] (RatFunc (ZMod 3))))

lemma three_F : (3 : F) = 0 := by
  have : ((3 : ℕ) : F) = 0 := CharP.cast_eq_zero F 3
  simpa using this

lemma memx (a : F) (ha : a * dF a = 1) : (X ^ 2 - C (a ^ 2) : F[X]) ∈ Dsub := by
  rw [mem_Dsub, map_sub, δ_C, Derivation.leibniz_pow, δ_X, Derivation.leibniz_pow]
  simp [ha]
  rw [show (C 2 : F[X]) = 2 from map_ofNat C 2]
  ring

lemma memy (a : F) : (X ^ 3 - C (a ^ 3) : F[X]) ∈ Dsub :=
  Dsub.sub_mem ypoly_mem (Ccube_mem a)

noncomputable def Ia (a : F) (ha : a * dF a = 1) : Ideal D :=
  Ideal.span {⟨_, memx a ha⟩, ⟨_, memy a⟩}

lemma a_ne_zero {a : F} (ha : a * dF a = 1) : a ≠ 0 := by
  rintro rfl; simp at ha

lemma map_Ia (a : F) (ha : a * dF a = 1) :
    (Ia a ha).map (algebraMap D F[X]) = Ideal.span {X - C a} := by
  rw [Ia, Ideal.map_span, Set.image_pair]
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨X + C a, by change (X ^ 2 - C (a ^ 2) : F[X]) = _; rw [C_pow]; ring⟩
    · rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      exact ⟨X ^ 2 + C a * X + C a ^ 2, by change (X ^ 3 - C (a ^ 3) : F[X]) = _; rw [C_pow]; ring⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have ha0 := a_ne_zero ha
    have e : (X - C a : F[X]) = C (a ^ 2)⁻¹ * (X ^ 3 - C (a ^ 3)) - (C (a ^ 2)⁻¹ * X) * (X ^ 2 - C (a ^ 2)) := by
      have : C (a ^ 2)⁻¹ * C (a ^ 2) = (1 : F[X]) := by
        rw [← C_mul, inv_mul_cancel₀ (pow_ne_zero 2 ha0), C_1]
      simp only [C_pow] at this ⊢
      linear_combination -(X - C a) * this
    rw [e]
    apply Ideal.sub_mem
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))

lemma Ia_mem (a : F) (ha : a * dF a = 1) : Ia a ha ∈ nonZeroDivisors (Ideal D) := by
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  have : (⟨_, memy a⟩ : D) ∈ Ia a ha := Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  rw [h, Submodule.zero_eq_bot, Ideal.mem_bot] at this
  have h2 := congrArg Subtype.val this
  exact X_pow_sub_C_ne_zero (by norm_num) _ h2

lemma eval_δ (p : F[X]) : eval 0 (δ p) = eval 0 (derivative p) := by
  simp [δ_apply]

lemma Ia_inj (a b : F) (ha : a * dF a = 1) (hb : b * dF b = 1)
    (h : ClassGroup.mk0 ⟨Ia a ha, Ia_mem a ha⟩ = ClassGroup.mk0 ⟨Ia b hb, Ia_mem b hb⟩) : a = b := by
  rw [ClassGroup.mk0_eq_mk0_iff] at h
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  have hm := congrArg (Ideal.map (algebraMap D F[X])) hxy
  simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_Ia] at hm
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_span_singleton] at hm
  obtain ⟨u, hu⟩ := hm
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hx' : (x : F[X]) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hc0 : c ≠ 0 := hc.ne_zero
  change (x : F[X]) * (X - C a) * (u : F[X]) = (y : F[X]) * (X - C b) at hu
  rw [← hcu] at hu
  have hdx : δ (x : F[X]) = 0 := x.2
  have hdy : δ (y : F[X]) = 0 := y.2
  set P : F[X] := (X - C a) * C c with hP
  set Q : F[X] := X - C b with hQ
  have h1 : (x : F[X]) * P = y * Q := by rw [hP, ← mul_assoc]; exact hu
  have h2 : (x : F[X]) * δ P = y * δ Q := by
    have := congrArg δ h1
    rw [δ.leibniz (x : F[X]) P, δ.leibniz (y : F[X]) Q, hdx, hdy, smul_zero, smul_zero, add_zero, add_zero,
      smul_eq_mul, smul_eq_mul] at this
    exact this
  have h3 : (x : F[X]) * (P * δ Q - δ P * Q) = 0 := by
    linear_combination δ Q * h1 - Q * h2
  have h4 : P * δ Q - δ P * Q = 0 := (mul_eq_zero.mp h3).resolve_left hx'
  clear_value P Q
  have h5 := congrArg (eval 0) h4
  rw [eval_sub, eval_mul, eval_mul, eval_δ, eval_δ, hP, hQ] at h5
  simp at h5
  have : c * (b - a) = 0 := by linear_combination h5
  have := (mul_eq_zero.mp this).resolve_left hc0
  exact (sub_eq_zero.mp this).symm

lemma coord1 (c0 c1 c2 : k)
    (h : algebraMap k F c0 + algebraMap k F c1 * τ + algebraMap k F c2 * τ ^ 2 = 0) : c1 = 0 := by
  have e : algebraMap k F c0 + algebraMap k F c1 * τ + algebraMap k F c2 * τ ^ 2
      = AdjoinRoot.mk fpoly (C c0 + C c1 * X + C c2 * X ^ 2) := by
    simp [τ, AdjoinRoot.algebraMap_eq, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [e, AdjoinRoot.mk_eq_zero] at h
  have hdeg : (C c0 + C c1 * X + C c2 * X ^ 2 : k[X]).natDegree < fpoly.natDegree := by
    rw [fpoly_natDegree]
    have : (C c0 + C c1 * X + C c2 * X ^ 2 : k[X]).natDegree ≤ 2 := by compute_degree
    omega
  have h0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt h hdeg
  have := congrArg (fun p => Polynomial.coeff p 1) h0
  simpa [coeff_X, coeff_C] using this

lemma exists_gamma (β : k) : ∃ γ : k, t * γ ^ 3 + 1 * γ + (-β ^ 3) = 0 :=
  IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' 3 3 t 1 (-β ^ 3) dvd_rfl (by norm_num)
    one_ne_zero

noncomputable def gam (β : k) : k := (exists_gamma β).choose

noncomputable def aOf (β : k) : F :=
  algebraMap k F (β ^ 2 / gam β) + algebraMap k F β * τ + algebraMap k F (gam β) * τ ^ 2

lemma gam_ne (β : k) (hβ : β ≠ 0) : gam β ≠ 0 := by
  intro h0
  have := (exists_gamma β).choose_spec
  rw [show (exists_gamma β).choose = gam β from rfl, h0] at this
  apply hβ
  have : β ^ 3 = 0 := by linear_combination -this
  exact pow_eq_zero_iff (by norm_num) |>.mp this

lemma aOf_spec (β : k) (hβ : β ≠ 0) : aOf β * dF (aOf β) = 1 := by
  have hG := gam_ne β hβ
  have hγ := (exists_gamma β).choose_spec
  rw [show (exists_gamma β).choose = gam β from rfl] at hγ
  have hAG : (β ^ 2 / gam β) * gam β = β ^ 2 := div_mul_cancel₀ _ hG
  set A := algebraMap k F (β ^ 2 / gam β) with hA
  set B := algebraMap k F β with hB
  set G := algebraMap k F (gam β) with hGdef
  set T := algebraMap k F t with hT
  have hAG' : A * G = B ^ 2 := by rw [hA, hB, hGdef, ← map_mul, hAG, map_pow]
  have hγ' : T * G ^ 3 + G - B ^ 3 = 0 := by
    have := congrArg (algebraMap k F) hγ
    simp only [map_add, map_mul, map_pow, map_neg, map_one, map_zero, one_mul] at this
    rw [hT, hGdef, hB]; linear_combination this
  have hG' : G ≠ 0 := by
    rw [hGdef]; exact (_root_.map_ne_zero _).mpr hG
  have hd : dF (aOf β) = B + 2 * G * τ := by
    rw [aOf, map_add, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow,
      dF_algebraMap, dF_algebraMap, dF_algebraMap, dF_τ]
    simp only [smul_eq_mul, smul_zero, add_zero, zero_add, nsmul_eq_mul, mul_one, pow_one,
      Nat.cast_ofNat, ← hA, ← hB, ← hGdef]
    ring
  have h3 := three_F
  have hτ : τ ^ 3 = T := τ_cube
  rw [hd]
  apply mul_left_cancel₀ hG'
  rw [aOf, ← hA, ← hB, ← hGdef]
  linear_combination (B + 2 * G * τ) * hAG' + 2 * G ^ 3 * hτ - hγ' + (B ^ 2 * G * τ + B * G ^ 2 * τ ^ 2 + G ^ 3 * T) * h3

lemma aOf_inj (β₁ β₂ : k) (h : aOf β₁ = aOf β₂) : β₁ = β₂ := by
  have := coord1 (β₁ ^ 2 / gam β₁ - β₂ ^ 2 / gam β₂) (β₁ - β₂) (gam β₁ - gam β₂) (by
    simp only [map_sub]; rw [aOf, aOf] at h; linear_combination h)
  exact sub_eq_zero.mp this

lemma S_infinite : Set.Infinite {a : F | a * dF a = 1} := by
  have hinf : Set.Infinite ({0}ᶜ : Set k) := (Set.finite_singleton 0).infinite_compl
  haveI := hinf.to_subtype
  apply Set.infinite_of_injective_forall_mem (f := fun β : ({0}ᶜ : Set k) => aOf β.1)
  · intro x y hxy
    exact Subtype.ext (aOf_inj _ _ hxy)
  · intro x
    exact aOf_spec x.1 x.2

lemma classGroup_infinite : Infinite (ClassGroup D) := by
  haveI := S_infinite.to_subtype
  refine Infinite.of_injective
    (fun a : {a : F | a * dF a = 1} => ClassGroup.mk0 ⟨Ia a.1 a.2, Ia_mem a.1 a.2⟩) ?_
  intro a b hab
  exact Subtype.ext (Ia_inj a.1 b.1 a.2 b.2 hab)

end OMA.MO241808

theorem OMA.solution : type_of% @OMA.S_mo_241808.main := by
  intro h
  have hfin := h OMA.MO241808.D OMA.MO241808.K OMA.MO241808.L
  rw [OMA.MO241808.extHom_eq_one, MonoidHom.ker_one] at hfin
  have : Finite (ClassGroup OMA.MO241808.D) := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  have := OMA.MO241808.classGroup_infinite
  exact not_finite (ClassGroup OMA.MO241808.D)
