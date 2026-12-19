import OMAStatements.S_mo_325296

namespace OMA.X_mo_325296

open Polynomial TensorProduct
open scoped TensorProduct

-- The cusp ring has a nonflat intersection of two principal ideals.
section BaseRing

universe c

variable (K : Type c) [Field K]

noncomputable def cusp : Subring (Polynomial K) where
  carrier := {p | p.coeff 1 = 0}
  zero_mem' := by simp
  one_mem' := by change (1 : Polynomial K).coeff 1 = 0; simp [coeff_one]
  add_mem' := by
    intro a b ha hb
    change (a + b).coeff 1 = 0
    rw [coeff_add, show a.coeff 1 = 0 from ha, show b.coeff 1 = 0 from hb, add_zero]
  mul_mem' := by
    intro a b ha hb
    change (a * b).coeff 1 = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    have hh := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have hi : i = 1 ∨ j = 1 := by omega
    rcases hi with rfl | rfl
    · rw [show a.coeff 1 = 0 from ha, zero_mul]
    · rw [show b.coeff 1 = 0 from hb, mul_zero]
  neg_mem' := by intro a ha; change (-a).coeff 1 = 0; simp [coeff_neg, show a.coeff 1 = 0 from ha]

noncomputable abbrev Base := cusp K

variable {K}

noncomputable def sq : (Base K) := ⟨(X : Polynomial K)^2, by change ((X : Polynomial K)^_).coeff 1 = 0; simp [coeff_X_pow]⟩
noncomputable def cube : (Base K) := ⟨(X : Polynomial K)^3, by change ((X : Polynomial K)^_).coeff 1 = 0; simp [coeff_X_pow]⟩
noncomputable def fourth : (Base K) := ⟨(X : Polynomial K)^4, by change ((X : Polynomial K)^_).coeff 1 = 0; simp [coeff_X_pow]⟩

theorem sq_ne : sq (K := K) ≠ 0 := by
  intro h
  have hz := congrArg (fun a : (Base K) => (a : Polynomial K).coeff 2) h
  norm_num [sq] at hz

theorem cube_ne : cube (K := K) ≠ 0 := by
  intro h
  have hz := congrArg (fun a : (Base K) => (a : Polynomial K).coeff 3) h
  norm_num [cube] at hz

noncomputable def residue : (Base K) →+* K := (evalRingHom (0 : K)).comp (cusp K).subtype

noncomputable instance : Algebra (Base K) K := residue.toAlgebra

@[simp] theorem residue_apply (a : (Base K)) : residue a = (a : Polynomial K).coeff 0 := by
  simp [residue, coeff_zero_eq_eval_zero]

noncomputable def maxideal : Ideal (Base K) := RingHom.ker residue

noncomputable def seam : Ideal (Base K) := Ideal.span {sq} ⊓ Ideal.span {cube}

noncomputable def m2 : (maxideal (K := K)) := ⟨sq, by change residue sq = 0; norm_num [sq]⟩
noncomputable def m3 : (maxideal (K := K)) := ⟨cube, by change residue cube = 0; norm_num [cube]⟩

noncomputable def i5 : (seam (K := K)) := ⟨sq * cube,
  ⟨Ideal.mem_span_singleton.2 ⟨cube, rfl⟩,
    Ideal.mem_span_singleton.2 ⟨sq, mul_comm _ _⟩⟩⟩

noncomputable def i6 : (seam (K := K)) := ⟨cube * cube,
  ⟨Ideal.mem_span_singleton.2 ⟨fourth, by
      apply Subtype.ext
      change (X : Polynomial K)^3 * X^3 = X^2 * X^4
      ring⟩,
    Ideal.mem_span_singleton.2 ⟨cube, rfl⟩⟩⟩

theorem maxideal_lt_two (a : (maxideal (K := K))) (n : ℕ) (hn : n < 2) :
    ((a.val : (Base K)) : Polynomial K).coeff n = 0 := by
  interval_cases n
  · have he : residue a.val = 0 := a.property
    simpa only [residue_apply] using he
  · exact a.val.property

theorem seam_lt_five (b : (seam (K := K))) (n : ℕ) (hn : n < 5) :
    ((b.val : (Base K)) : Polynomial K).coeff n = 0 := by
  obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.1 b.property.1
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 b.property.2
  have hp' : (b.val : Polynomial K) = X ^ 2 * (p : Polynomial K) := congrArg Subtype.val hp
  have hq' : (b.val : Polynomial K) = X ^ 3 * (q : Polynomial K) := congrArg Subtype.val hq
  interval_cases n
  · rw [hq', mul_comm, coeff_mul_X_pow']
    norm_num
  · rw [hq', mul_comm, coeff_mul_X_pow']
    norm_num
  · rw [hq', mul_comm, coeff_mul_X_pow']
    norm_num
  · rw [hp', mul_comm, coeff_mul_X_pow']
    exact p.property
  · rw [hq', mul_comm, coeff_mul_X_pow']
    exact q.property

noncomputable def leadingOn (I : Ideal (Base K)) (n : ℕ)
    (hI : ∀ x : I, ∀ k, k + 1 < n → (x.val : Polynomial K).coeff k = 0) : I →ₗ[(Base K)] K where
  toFun x := (x.val : Polynomial K).coeff n
  map_add' x y := coeff_add _ _ _
  map_smul' r x := by
    change ((r : Polynomial K) * (x.val : Polynomial K)).coeff n =
      residue r * (x.val : Polynomial K).coeff n
    rw [residue_apply, coeff_mul]
    refine Finset.sum_eq_single (0, n) ?_ (by simp)
    rintro ⟨i, j⟩ hij hne
    have h := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have hi : 0 < i := by
      by_contra! hi
      have : i = 0 := by omega
      subst i
      obtain rfl : j = n := by omega
      contradiction
    by_cases hi' : i = 1
    · subst i
      simp [show (r : Polynomial K).coeff 1 = 0 from r.property]
    · simp [hI x j (by omega)]

-- Two coefficient functionals detect a tensor killed by inclusion into the ring.
noncomputable def detector : (maxideal (K := K)) ⊗[(Base K)] (seam (K := K)) →ₗ[(Base K)] K :=
  (TensorProduct.lift (LinearMap.mul (Base K) K)).comp (TensorProduct.map
    (leadingOn (maxideal (K := K)) 3 (fun x k hk => maxideal_lt_two x k (by omega)))
    (leadingOn (seam (K := K)) 5 (fun x k hk => seam_lt_five x k (by omega))))

theorem seam_not_flat : ¬ Module.Flat (Base K) (seam (K := K)) := by
  intro hf
  let z : (maxideal (K := K)) ⊗[(Base K)] (seam (K := K)) := m3 ⊗ₜ[(Base K)] i5 - m2 ⊗ₜ[(Base K)] i6
  have hmap := Module.Flat.rTensor_preserves_injective_linearMap (M := (seam (K := K)))
    (maxideal (K := K)).subtype Subtype.val_injective
  have hz : ((maxideal (K := K)).subtype.rTensor (seam (K := K))) z = 0 := by
    apply (TensorProduct.lid (Base K) (seam (K := K))).injective
    simp only [z, map_sub, LinearMap.rTensor_tmul, map_zero, TensorProduct.lid_tmul]
    apply sub_eq_zero.mpr
    apply Subtype.ext
    change cube * (sq * cube) = sq * (cube * cube)
    ring
  have he : z = 0 := hmap (hz.trans (map_zero _).symm)
  have hh := congrArg (detector (K := K)) he
  norm_num [detector, z, leadingOn, m3, m2, i5, i6, sq, cube, coeff_X_pow, ← pow_add] at hh


end BaseRing

-- The chart ideal consists of polynomials satisfying a condition on the constant term.
-- Inverting the chart coordinate removes that condition.
section Charts

variable {R : Type*} [CommRing R]

noncomputable def chartIdeal (a : R) : Ideal (Polynomial R) :=
  (Ideal.span {a}).comap (evalRingHom 0)

noncomputable abbrev Chart (a : R) := TrivSqZeroExt (Polynomial R) (chartIdeal a)

noncomputable abbrev Across (R : Type*) [CommRing R] := TrivSqZeroExt (LaurentPolynomial R) (LaurentPolynomial R)

theorem chart_mem {a : R} {p : Polynomial R} : p ∈ chartIdeal a ↔ a ∣ p.coeff 0 := by
  change Polynomial.eval 0 p ∈ Ideal.span {a} ↔ _
  rw [← coeff_zero_eq_eval_zero, Ideal.mem_span_singleton]

noncomputable def chartLin (a : R) : R × Polynomial R →ₗ[R] chartIdeal a where
  toFun x := ⟨C (a * x.1) + X * x.2, chart_mem.2 (by simp)⟩
  map_add' x y := by
    apply Subtype.ext
    change C (a * (x.1 + y.1)) + X * (x.2 + y.2) = (C (a * x.1) + X * x.2) + (C (a * y.1) + X * y.2)
    simp only [mul_add, map_add]
    abel
  map_smul' r x := by
    apply Subtype.ext
    change C (a * (r * x.1)) + X * (r • x.2) = r • (C (a * x.1) + X * x.2)
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, mul_add]
    rw [← map_mul]
    have h₁ : a * (r * x.1) = r * (a * x.1) := by ring
    rw [h₁]
    ring

theorem chartLin_surjective (a : R) : Function.Surjective (chartLin a) := by
  intro p
  obtain ⟨r, hr⟩ := chart_mem.1 p.property
  refine ⟨⟨r, p.val.divX⟩, Subtype.ext ?_⟩
  change C (a * r) + X * p.val.divX = p.val
  rw [← hr, add_comm, X_mul_divX_add]

theorem chartLin_injective [IsDomain R] {a : R} (ha : a ≠ 0) : Function.Injective (chartLin a) := by
  intro p q hpq
  have h := congrArg Subtype.val hpq
  change C (a * p.1) + X * p.2 = C (a * q.1) + X * q.2 at h
  have h0 := congrArg (fun p : Polynomial R => p.coeff 0) h
  simp at h0
  have he : p.1 = q.1 := h0.resolve_right ha
  rw [he, add_right_inj] at h
  exact Prod.ext he (mul_left_cancel₀ X_ne_zero h)

noncomputable def intoAcross {a : R} (f : Polynomial R →+* LaurentPolynomial R) : Chart a →+* Across R where
  toFun x := ⟨f x.fst, f x.snd.val⟩
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> apply map_add
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · apply map_mul
    · change f (x.fst * y.snd.val + x.snd.val * y.fst) = f x.fst * f y.snd.val + f x.snd.val * f y.fst
      rw [map_add, map_mul, map_mul]

theorem intoAcross_inj {a : R} {f : Polynomial R →+* LaurentPolynomial R} (hf : Function.Injective f) :
    Function.Injective (intoAcross (a := a) f) := by
  intro x y h
  exact TrivSqZeroExt.ext (hf (congrArg TrivSqZeroExt.fst h)) (Subtype.ext (hf (congrArg TrivSqZeroExt.snd h)))

noncomputable def chartT (a : R) : Chart a := TrivSqZeroExt.inl Polynomial.X

noncomputable def forward (a : R) : Chart a →+* Across R := intoAcross Polynomial.toLaurent

noncomputable def backward (a : R) : Chart a →+* Across R :=
  intoAcross (LaurentPolynomial.invert.toRingEquiv.toRingHom.comp Polynomial.toLaurent)

theorem forward_pow (a : R) (n : ℕ) : forward a (chartT a ^ n) =
    TrivSqZeroExt.inl (LaurentPolynomial.T (n : ℤ)) := by
  change forward a ((TrivSqZeroExt.inlHom _ _ Polynomial.X) ^ n) = _
  rw [← map_pow]
  apply TrivSqZeroExt.ext
  · exact Polynomial.toLaurent_X_pow n
  · change Polynomial.toLaurent (0 : Polynomial R) = 0
    exact map_zero _

noncomputable instance forwardAlgebra (a : R) : Algebra (Chart a) (Across R) := (forward a).toAlgebra

theorem forward_localization (a : R) : IsLocalization.Away (chartT a) (Across R) where
  map_units := by
    rintro ⟨m, ⟨n, rfl⟩⟩
    change IsUnit (forward a (chartT a ^ n))
    rw [forward_pow]
    exact (LaurentPolynomial.isUnit_T (n : ℤ)).map (TrivSqZeroExt.inlHom _ _)
  surj x := by
    obtain ⟨i, p, hp⟩ := x.fst.exists_T_pow
    obtain ⟨j, q, hq⟩ := x.snd.exists_T_pow
    let n := i + j + 1
    let m : Submonoid.powers (chartT a) := ⟨chartT a ^ n, ⟨n, rfl⟩⟩
    let y : Chart a := ⟨p * X ^ (j + 1), ⟨q * X ^ (i + 1), chart_mem.2 (by simp)⟩⟩
    refine ⟨⟨y, m⟩, ?_⟩
    change x * forward a (chartT a ^ n) = forward a y
    rw [forward_pow]
    apply TrivSqZeroExt.ext
    · change x.fst * LaurentPolynomial.T (n : ℤ) = Polynomial.toLaurent (p * X ^ (j + 1))
      rw [map_mul, hp, Polynomial.toLaurent_X_pow, LaurentPolynomial.mul_T_assoc]
      congr 2
    · change (x * (TrivSqZeroExt.inl (LaurentPolynomial.T (n : ℤ)) : Across R)).snd =
        Polynomial.toLaurent (q * X ^ (i + 1))
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, smul_zero, zero_add,
        map_mul, hq, Polynomial.toLaurent_X_pow, LaurentPolynomial.mul_T_assoc]
      change x.snd * LaurentPolynomial.T (n : ℤ) = _
      congr 2
      simp [n, Nat.cast_add]
      ring
  exists_of_eq := by
    intro x y h
    have hxy := intoAcross_inj (a := a) Polynomial.toLaurent_injective h
    exact ⟨1, by rw [hxy]⟩

noncomputable def acrossInvert : Across R →+* Across R where
  toFun x := ⟨LaurentPolynomial.invert x.fst, LaurentPolynomial.invert x.snd⟩
  map_one' := TrivSqZeroExt.ext (map_one LaurentPolynomial.invert) (map_zero LaurentPolynomial.invert)
  map_zero' := TrivSqZeroExt.ext (map_zero LaurentPolynomial.invert) (map_zero LaurentPolynomial.invert)
  map_add' x y := by apply TrivSqZeroExt.ext <;> apply map_add
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · apply map_mul
    · change LaurentPolynomial.invert (x.fst * y.snd + x.snd * y.fst) =
        LaurentPolynomial.invert x.fst * LaurentPolynomial.invert y.snd +
          LaurentPolynomial.invert x.snd * LaurentPolynomial.invert y.fst
      rw [map_add, map_mul, map_mul]

theorem acrossInvert_involutive : Function.Involutive (acrossInvert (R := R)) := by
  intro x
  exact TrivSqZeroExt.ext (LaurentPolynomial.involutive_invert x.fst) (LaurentPolynomial.involutive_invert x.snd)


noncomputable def splitChart (a : R) : Chart a ≃ₗ[R] Polynomial R × chartIdeal a where
  toFun x := ⟨x.fst, x.snd⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem chart_flat [IsDomain R] {a : R} (ha : a ≠ 0) : Module.Flat R (Chart a) := by
  have he := LinearEquiv.ofBijective (chartLin a) ⟨chartLin_injective ha, chartLin_surjective a⟩
  exact Module.Flat.of_linearEquiv ((splitChart a).trans ((LinearEquiv.refl R (Polynomial R)).prodCongr he.symm))

theorem chart_ideal_fg (a : R) : (chartIdeal a).FG := by
  rw [show chartIdeal a = Ideal.span {C a, X} from ?_]
  · exact Submodule.fg_span (Set.finite_singleton _ |>.insert _)
  apply le_antisymm
  · intro p hp
    obtain ⟨r, hr⟩ := chart_mem.1 hp
    rw [← X_mul_divX_add p, hr, map_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · apply Ideal.span_le.2
    intro p hp
    rcases hp with rfl | hp
    · exact chart_mem.2 (by simp)
    · rcases hp with rfl
      exact chart_mem.2 (by simp)

theorem chart_ft (a : R) : Algebra.FiniteType R (Chart a) := by
  let : Module.Finite (Polynomial R) (chartIdeal a) := Module.Finite.of_fg (chart_ideal_fg a)
  let e : Chart a ≃ₗ[Polynomial R] Polynomial R × chartIdeal a :=
    { toFun := fun x => ⟨x.fst, x.snd⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let : Module.Finite (Polynomial R) (Chart a) := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  exact Algebra.FiniteType.trans (S := Polynomial R) inferInstance inferInstance

end Charts

section Schemes

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {R : Type u} [CommRing R]

-- Glue the affine charts by inverting the Laurent coordinate on the second chart.
noncomputable def leftLeg (a : R) : Spec (.of (Across R)) ⟶ Spec (.of (Chart a)) :=
  Spec.map (CommRingCat.ofHom (forward a))

noncomputable def rightLeg (a : R) : Spec (.of (Across R)) ⟶ Spec (.of (Chart a)) :=
  Spec.map (CommRingCat.ofHom (backward a))

noncomputable instance leftLeg_open (a : R) : IsOpenImmersion (leftLeg a) := by
  let := forward_localization a
  let e := IsLocalization.algEquiv (Submonoid.powers (chartT a)) (Localization.Away (chartT a)) (Across R)
  have hcomp : forward a = e.toRingEquiv.toRingHom.comp (algebraMap (Chart a) (Localization.Away (chartT a))) := by
    apply RingHom.ext
    intro x
    exact (e.commutes x).symm
  rw [leftLeg, hcomp]
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Chart a) (Localization.Away (chartT a))) ≫
    CommRingCat.ofHom e.toRingEquiv.toRingHom))
  rw [Spec.map_comp]
  let E : CommRingCat.of (Localization.Away (chartT a)) ≅ CommRingCat.of (Across R) := e.toRingEquiv.toCommRingCatIso
  change IsOpenImmersion (Spec.map E.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Chart a) (Localization.Away (chartT a)))))
  infer_instance

noncomputable instance rightLeg_open (a : R) : IsOpenImmersion (rightLeg a) := by
  let e := RingEquiv.ofBijective acrossInvert (acrossInvert_involutive.bijective :
    Function.Bijective (acrossInvert (R := R)))
  have hcomp : backward a = e.toRingHom.comp (forward a) := rfl
  rw [rightLeg, hcomp]
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (forward a) ≫ CommRingCat.ofHom e.toRingHom))
  rw [Spec.map_comp]
  let E : CommRingCat.of (Across R) ≅ CommRingCat.of (Across R) := e.toCommRingCatIso
  change IsOpenImmersion (Spec.map E.hom ≫ leftLeg a)
  infer_instance

noncomputable abbrev diagram (a b : R) := span (leftLeg a) (rightLeg b)

noncomputable abbrev family (a b : R) := pushout (leftLeg a) (rightLeg b)

noncomputable def chartStructure (a : R) : Spec (.of (Chart a)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Chart a)))

theorem chart_compat (a b : R) : leftLeg a ≫ chartStructure a = rightLeg b ≫ chartStructure b := by
  rw [leftLeg, rightLeg, chartStructure, chartStructure, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (Polynomial.toLaurent (C (r : R)), Polynomial.toLaurent (0 : Polynomial R)) =
    (LaurentPolynomial.invert (Polynomial.toLaurent (C (r : R))), LaurentPolynomial.invert (Polynomial.toLaurent (0 : Polynomial R)))
  simp

noncomputable def projection (a b : R) : family a b ⟶ Spec (.of R) :=
  pushout.desc (chartStructure a) (chartStructure b) (chart_compat a b)

noncomputable instance family_coverInl (a b : R) : IsOpenImmersion (pushout.inl (leftLeg a) (rightLeg b)) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (diagram a b) WalkingSpan.left))

noncomputable instance family_coverInr (a b : R) : IsOpenImmersion (pushout.inr (leftLeg a) (rightLeg b)) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (diagram a b) WalkingSpan.right))

theorem family_cover (a b : R) (x : family a b) :
    x ∈ Set.range (pushout.inl (leftLeg a) (rightLeg b)) ∨
      x ∈ Set.range (pushout.inr (leftLeg a) (rightLeg b)) := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram a b) x
  cases i with
  | none =>
    change (Spec (.of (Across R))).carrier at y
    exact Or.inl ⟨leftLeg a y, by
      rw [← Scheme.Hom.comp_apply]
      exact (congrArg (fun f : Spec (.of (Across R)) ⟶ family a b => f y)
        (colimit.w (diagram a b) WalkingSpan.Hom.fst)).trans hy⟩
  | some i =>
    cases i
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩

theorem family_overlap (a b : R) {x : Spec (.of (Chart a))} {y : Spec (.of (Chart b))}
    (h : pushout.inl (leftLeg a) (rightLeg b) x = pushout.inr (leftLeg a) (rightLeg b) y) :
    ∃ z : Spec (.of (Across R)), leftLeg a z = x ∧ rightLeg b z = y := by
  obtain ⟨k, ki, kj, z, h₁, h₂⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram a b)
    (i := WalkingSpan.left) (j := WalkingSpan.right)).1 h
  cases k with
  | none =>
    obtain rfl : ki = WidePushoutShape.Hom.init WalkingPair.left := Subsingleton.elim _ _
    obtain rfl : kj = WidePushoutShape.Hom.init WalkingPair.right := Subsingleton.elim _ _
    exact ⟨z, h₁, h₂⟩
  | some k =>
    cases k
    · exact nomatch (show WalkingSpan.Hom WalkingSpan.left WalkingSpan.right from kj)
    · exact nomatch (show WalkingSpan.Hom WalkingSpan.right WalkingSpan.left from ki)


abbrev chartParam (a b : R) (i : Bool) : R := if i then b else a

noncomputable def chartIn (a b : R) : ∀ i : Bool,
    Spec (.of (Chart (chartParam a b i))) ⟶ family a b
  | false => pushout.inl (leftLeg a) (rightLeg b)
  | true => pushout.inr (leftLeg a) (rightLeg b)

instance chartIn_open (a b : R) (i : Bool) : IsOpenImmersion (chartIn a b i) := by
  cases i <;> dsimp [chartIn] <;> infer_instance

noncomputable def familyOpenCover (a b : R) : (family a b).OpenCover where
  I₀ := Bool
  X i := Spec (.of (Chart (chartParam a b i)))
  f := chartIn a b
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, inferInstance⟩
    intro x
    rcases family_cover a b x with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩

theorem chart_projection (a b : R) (i : Bool) :
    chartIn a b i ≫ projection a b = chartStructure (chartParam a b i) := by
  cases i
  · exact pushout.inl_desc _ _ _
  · exact pushout.inr_desc _ _ _

theorem projection_property (P : MorphismProperty Scheme) (Q : ∀ {A B : Type _}
    [CommRing A] [CommRing B], (A →+* B) → Prop) [HasRingHomProperty P @Q]
    (a b : R) (h : ∀ i, P (chartStructure (chartParam a b i))) : P (projection a b) := by
  let : ∀ i, IsAffine ((familyOpenCover a b).X i) := fun i =>
    inferInstanceAs (IsAffine (Spec (.of (Chart (chartParam a b i)))))
  apply HasRingHomProperty.of_source_openCover (familyOpenCover a b)
  intro i
  change Bool at i
  change Q (chartIn a b i ≫ projection a b).appTop.hom
  rw [chart_projection]
  exact HasRingHomProperty.appTop P _ (h i)

theorem projection_flat [IsDomain R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    AlgebraicGeometry.Flat (projection a b) := by
  apply projection_property @AlgebraicGeometry.Flat @RingHom.Flat a b
  intro i
  apply AlgebraicGeometry.Flat.SpecMap_iff.2
  apply RingHom.flat_algebraMap_iff.2
  apply chart_flat
  cases i <;> assumption

theorem projection_finiteType (a b : R) : LocallyOfFiniteType (projection a b) := by
  apply projection_property @LocallyOfFiniteType @RingHom.FiniteType a b
  intro i
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
    (RingHom.finiteType_algebraMap.2 (chart_ft _))

noncomputable def chartEval {B : Type u} [CommRing B] {a : R}
    (β : R →+* B) (t : B) : Chart a →+* B :=
  (Polynomial.eval₂RingHom β t).comp (TrivSqZeroExt.fstHom (Polynomial R) _ _).toRingHom

theorem chartEval_algebra {B : Type u} [CommRing B] {a : R} (β : R →+* B) (t : B) (r : R) :
    chartEval (a := a) β t (algebraMap R (Chart a) r) = β r := by
  change Polynomial.eval₂ β t (C r) = β r
  exact eval₂_C _ _

theorem chartEval_map {B : Type u} [CommRing B] {a : R}
    (β : R →+* B) (t : B) {C' : Type u} [CommRing C'] (ψ : B →+* C') :
    ψ.comp (chartEval (a := a) β t) = chartEval (ψ.comp β) (ψ t) := by
  apply RingHom.ext
  intro x
  change ψ (x.fst.eval₂ β t) = x.fst.eval₂ (ψ.comp β) (ψ t)
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum, Polynomial.sum, map_sum]
  simp [map_mul]

theorem chartHom_eq_eval {B : Type u} [CommRing B] [IsDomain B] {a : R} (g : Chart a →+* B) :
    g = chartEval (g.comp (algebraMap R (Chart a))) (g (chartT a)) := by
  let i := TrivSqZeroExt.inlHom (Polynomial R) (chartIdeal a)
  have hi : g.comp i = Polynomial.eval₂RingHom (g.comp (algebraMap R (Chart a))) (g (chartT a)) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      rfl
    · simp [i, chartT]
  apply RingHom.ext
  intro x
  have hn : g (TrivSqZeroExt.inr x.snd) = 0 := by
    apply mul_self_eq_zero.1
    rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
  have hx : x = i x.fst + TrivSqZeroExt.inr x.snd := by
    apply TrivSqZeroExt.ext <;> simp [i]
  conv_lhs => rw [hx, map_add, hn, add_zero]
  exact DFunLike.congr_fun hi x.fst

noncomputable def acrossEval {B : Type u} [CommRing B] (β : R →+* B) (t : Bˣ) : Across R →+* B :=
  (LaurentPolynomial.eval₂ β t).comp (TrivSqZeroExt.fstHom (LaurentPolynomial R) _ _).toRingHom

theorem acrossEval_forward {B : Type u} [CommRing B] (a : R) (β : R →+* B) (t : Bˣ) :
    (acrossEval β t).comp (forward a) = chartEval β ↑t := by
  apply RingHom.ext
  intro x
  exact LaurentPolynomial.eval₂_toLaurent β t x.fst

theorem Laurent_eval_invert {B : Type u} [CommRing B] (β : R →+* B) (t : Bˣ) (p : Polynomial R) :
    LaurentPolynomial.eval₂ β t (LaurentPolynomial.invert (Polynomial.toLaurent p)) =
      Polynomial.eval₂ β (↑t⁻¹ : B) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r =>
    simp [Polynomial.toLaurent_C_mul_T, Polynomial.eval₂_monomial]

theorem acrossEval_backward {B : Type u} [CommRing B] (a : R) (β : R →+* B) (t : Bˣ) :
    (acrossEval β t).comp (backward a) = chartEval β (↑t⁻¹ : B) := by
  apply RingHom.ext
  intro x
  exact Laurent_eval_invert β t x.fst


noncomputable abbrev specMap {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom f)

theorem family_factor {A : Type u} [CommRing A] [IsLocalRing A] {a b : R}
    (l : Spec (.of A) ⟶ family a b) :
    ∃ (i : Bool) (f : Chart (chartParam a b i) →+* A), specMap f ≫ chartIn a b i = l := by
  let U := familyOpenCover a b
  let i : Bool := U.idx (l (IsLocalRing.closedPoint A))
  have hy := U.covers (l (IsLocalRing.closedPoint A))
  have hr : Set.range l ⊆ Set.range (U.f i) := by
    rintro _ ⟨y, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map l.continuous).mem_open
      (IsOpenImmersion.isOpen_range (chartIn a b i)) hy
  let g : Spec (.of A) ⟶ Spec (.of (Chart (chartParam a b i))) := IsOpenImmersion.lift (chartIn a b i) l hr
  refine ⟨i, (Spec.preimage g).hom, ?_⟩
  change Spec.map (Spec.preimage g) ≫ chartIn a b i = l
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac (chartIn a b i) l hr

theorem switch_point {A : Type u} [CommRing A] (a b : R) (β : R →+* A) (t : Aˣ) :
    specMap (chartEval (a := a) β (↑t : A)) ≫ chartIn a b false =
      specMap (chartEval (a := b) β (↑t⁻¹ : A)) ≫ chartIn a b true := by
  have hl : specMap (chartEval (a := a) β (↑t : A)) = specMap (acrossEval β t) ≫ leftLeg a := by
    rw [leftLeg, ← Spec.map_comp]
    exact congrArg specMap (acrossEval_forward a β t).symm
  have hr : specMap (chartEval (a := b) β (↑t⁻¹ : A)) = specMap (acrossEval β t) ≫ rightLeg b := by
    rw [rightLeg, ← Spec.map_comp]
    exact congrArg specMap (acrossEval_backward b β t).symm
  rw [hl, hr, Category.assoc, Category.assoc]
  exact congrArg (fun g => specMap (acrossEval β t) ≫ g) pushout.condition

theorem chartEval_projection {A : Type u} [CommRing A] (a b : R) (i : Bool) (β : R →+* A) (t : A) :
    specMap (chartEval (a := chartParam a b i) β t) ≫ chartIn a b i ≫ projection a b = specMap β := by
  rw [chart_projection, chartStructure, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (chartEval_algebra β t)

theorem projection_quasiCompact (a b : R) : QuasiCompact (projection a b) := by
  let U := familyOpenCover a b
  let : Finite U.I₀ := inferInstanceAs (Finite Bool)
  let : ∀ i, CompactSpace (U.X i) := fun i => inferInstanceAs (CompactSpace (Spec (.of (Chart (chartParam a b i)))))
  let : CompactSpace (family a b) := U.compactSpace
  infer_instance

theorem family_intersection (a b : R) :
    Set.range (chartIn a b false) ∩ Set.range (chartIn a b true) =
      Set.range (leftLeg a ≫ chartIn a b false) := by
  ext z
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨q, rfl, rfl⟩ := family_overlap a b hy.symm
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨leftLeg a q, rfl⟩, ⟨rightLeg b q,
      congrArg (fun f : Spec (.of (Across R)) ⟶ family a b => f q) pushout.condition.symm⟩⟩

theorem projection_quasiSeparated (a b : R) : QuasiSeparated (projection a b) := by
  let U := familyOpenCover a b
  have : QuasiSeparatedSpace (family a b) := by
    refine Scheme.quasiSeparatedSpace_of_isOpenCover (fun i => (chartIn a b i).opensRange)
      U.isOpenCover_opensRange ?_ ?_
    · intro i
      exact isAffineOpen_opensRange _
    · intro i j
      change IsCompact (Set.range (chartIn a b i) ∩ Set.range (chartIn a b j))
      cases i <;> cases j
      · rw [Set.inter_self]
        exact isCompact_range (chartIn a b false).continuous
      · rw [family_intersection]
        exact isCompact_range (leftLeg a ≫ chartIn a b false).continuous
      · rw [Set.inter_comm, family_intersection]
        exact isCompact_range (leftLeg a ≫ chartIn a b false).continuous
      · rw [Set.inter_self]
        exact isCompact_range (chartIn a b true).continuous
  infer_instance


theorem specMap_inj {A B : Type u} [CommRing A] [CommRing B] :
    Function.Injective (specMap : (A →+* B) → (Spec (.of B) ⟶ Spec (.of A))) := by
  intro f g h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem specMap_comp {A B C' : Type u} [CommRing A] [CommRing B] [CommRing C']
    (φ : A →+* B) (ψ : B →+* C') : specMap (ψ.comp φ) = specMap ψ ≫ specMap φ :=
  Spec.map_comp (CommRingCat.ofHom φ) (CommRingCat.ofHom ψ)

theorem chart_over {A : Type u} [CommRing A] {a b : R} (i : Bool)
    (g : Chart (chartParam a b i) →+* A) (β : R →+* A)
    (he : specMap g ≫ chartIn a b i ≫ projection a b = specMap β) :
    g.comp (algebraMap R (Chart (chartParam a b i))) = β := by
  apply specMap_inj
  rw [specMap_comp]
  rwa [chart_projection] at he

theorem specEval_comp {A B : Type u} [CommRing A] [CommRing B] {a : R}
    (ψ : A →+* B) (β : R →+* A) (t : A) :
    specMap ψ ≫ specMap (chartEval (a := a) β t) = specMap (chartEval (a := a) (ψ.comp β) (ψ t)) := by
  rw [← specMap_comp, chartEval_map]

theorem switch_chart {A : Type u} [CommRing A] (a b : R) (i : Bool) (β : R →+* A) (t : Aˣ) :
    specMap (chartEval (a := chartParam a b i) β (↑t : A)) ≫ chartIn a b i =
      specMap (chartEval (a := chartParam a b (!i)) β (↑t⁻¹ : A)) ≫ chartIn a b (!i) := by
  cases i
  · exact switch_point a b β t
  · change _ = specMap (chartEval (a := a) β (↑t⁻¹ : A)) ≫ chartIn a b false
    simpa only [inv_inv] using (switch_point a b β t⁻¹).symm

-- A valuation ring contains either a fraction or its inverse.
theorem projection_valuative_exists (a b : R) : ValuativeCriterion.Existence (projection a b) := by
  intro Q
  obtain ⟨i, g, hg⟩ := family_factor Q.i₁
  let β := (Spec.preimage Q.i₂).hom
  let ψ := algebraMap Q.R Q.K
  have hi2 : specMap β = Q.i₂ := Spec.map_preimage Q.i₂
  have hβ : g.comp (algebraMap R _) = ψ.comp β := by
    apply chart_over i g
    rw [← Category.assoc, hg, Q.commSq.w, specMap_comp, hi2]
  let t := g (chartT (chartParam a b i))
  have hg' : specMap (chartEval (a := chartParam a b i) (ψ.comp β) t) ≫ chartIn a b i = Q.i₁ := by
    rw [← hβ, ← chartHom_eq_eval]
    exact hg
  have make_lift (j : Bool) (u : Q.R)
      (h : specMap (chartEval (a := chartParam a b j) (ψ.comp β) (ψ u)) ≫ chartIn a b j = Q.i₁) :
      Q.commSq.HasLift := by
    refine (CommSq.HasLift.iff Q.commSq).2 ⟨⟨specMap (chartEval (a := chartParam a b j) β u) ≫ chartIn a b j, ?_, ?_⟩⟩
    · rw [← Category.assoc, specEval_comp]
      exact h
    · rw [Category.assoc, chartEval_projection, hi2]
  by_cases hInt : IsLocalization.IsInteger Q.R t
  · obtain ⟨r, hr⟩ := hInt
    exact make_lift i r (hr.symm ▸ hg')
  · have ht : t ≠ 0 := fun ht => hInt ⟨0, by rw [map_zero, ht]⟩
    have hv := (ValuationRing.iff_isInteger_or_isInteger (R := Q.R) (K := Q.K)).1 inferInstance t
    obtain ⟨r, hr⟩ := hv.resolve_left hInt
    apply make_lift (!i) r
    rw [hr]
    exact (switch_chart a b i (ψ.comp β) (Units.mk0 t ht)).symm.trans hg'


noncomputable abbrev commonIdeal (a b : R) : Ideal R := Ideal.span {a} ⊓ Ideal.span {b}

noncomputable abbrev Constants (a b : R) := TrivSqZeroExt R (commonIdeal a b)

noncomputable def includeConstants {a b x : R} (hx : commonIdeal a b ≤ Ideal.span {x}) :
    Constants a b →+* Chart x where
  toFun r := ⟨C r.fst, ⟨C r.snd.val, chart_mem.2 (by simpa using Ideal.mem_span_singleton.1 (hx r.snd.property))⟩⟩
  map_one' := TrivSqZeroExt.ext (map_one C) (Subtype.ext (map_zero C))
  map_zero' := TrivSqZeroExt.ext (map_zero C) (Subtype.ext (map_zero C))
  map_add' r s := TrivSqZeroExt.ext (map_add C _ _) (Subtype.ext (map_add C _ _))
  map_mul' r s := by
    apply TrivSqZeroExt.ext
    · exact map_mul C _ _
    · apply Subtype.ext
      change C (r.fst * s.snd.val + r.snd.val * s.fst) = C r.fst * C s.snd.val + C r.snd.val * C s.fst
      rw [map_add, map_mul, map_mul]

noncomputable def leftConstants (a b : R) : Constants a b →+* Chart a :=
  includeConstants inf_le_left

noncomputable def rightConstants (a b : R) : Constants a b →+* Chart b :=
  includeConstants inf_le_right

theorem constants_compat (a b : R) : leftLeg a ≫ specMap (leftConstants a b) =
    rightLeg b ≫ specMap (rightConstants a b) := by
  change specMap (forward a) ≫ specMap (leftConstants a b) = specMap (backward b) ≫ specMap (rightConstants a b)
  rw [← specMap_comp, ← specMap_comp]
  apply congrArg specMap
  apply RingHom.ext
  intro r
  apply TrivSqZeroExt.ext <;> change Polynomial.toLaurent (C _) = LaurentPolynomial.invert (Polynomial.toLaurent (C _)) <;> simp

noncomputable def toConstants (a b : R) : family a b ⟶ Spec (.of (Constants a b)) :=
  pushout.desc (specMap (leftConstants a b)) (specMap (rightConstants a b)) (constants_compat a b)

theorem toConstants_l (a b : R) : chartIn a b false ≫ toConstants a b = specMap (leftConstants a b) :=
  pushout.inl_desc _ _ _

theorem toConstants_r (a b : R) : chartIn a b true ≫ toConstants a b = specMap (rightConstants a b) :=
  pushout.inr_desc _ _ _

theorem toConstants_over (a b : R) : toConstants a b ≫ specMap (algebraMap R (Constants a b)) = projection a b := by
  apply pushout.hom_ext
  · change chartIn a b false ≫ toConstants a b ≫ specMap (algebraMap R (Constants a b)) =
      chartIn a b false ≫ projection a b
    rw [← Category.assoc, toConstants_l, chart_projection, chartStructure, ← specMap_comp]
    apply congrArg specMap
    apply RingHom.ext
    intro r
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      change C (0 : R) = 0
      exact map_zero _
  · change chartIn a b true ≫ toConstants a b ≫ specMap (algebraMap R (Constants a b)) =
      chartIn a b true ≫ projection a b
    rw [← Category.assoc, toConstants_r, chart_projection, chartStructure, ← specMap_comp]
    apply congrArg specMap
    apply RingHom.ext
    intro r
    apply TrivSqZeroExt.ext
    · rfl
    · apply Subtype.ext
      change C (0 : R) = 0
      exact map_zero _

noncomputable def restrictTop {Y : Scheme.{u}} {A : Type u} [CommRing A] (i : Spec (.of A) ⟶ Y) :
    Γ(Y, ⊤) →+* A := (i.appTop ≫ (Scheme.ΓSpecIso (.of A)).hom).hom

noncomputable def pullTop {Y : Scheme.{u}} {A : Type u} [CommRing A] (f : Y ⟶ Spec (.of A)) :
    A →+* Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom

theorem restrict_spec {Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (i : Spec (.of A) ⟶ Y) (f : A →+* B) :
    restrictTop (specMap f ≫ i) = f.comp (restrictTop i) := by
  unfold restrictTop
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f), ← Category.assoc]
  rfl

theorem pull_spec {Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (f : Y ⟶ Spec (.of B)) (g : A →+* B) :
    pullTop (f ≫ specMap g) = (pullTop f).comp g := by
  unfold pullTop
  simp only [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem restrict_pull {Y : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (i : Spec (.of B) ⟶ Y) (f : Y ⟶ Spec (.of A)) (g : A →+* B)
    (h : i ≫ f = specMap g) : (restrictTop i).comp (pullTop f) = g := by
  unfold restrictTop pullTop
  change (((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop) ≫
    i.appTop ≫ (Scheme.ΓSpecIso (.of B)).hom).hom = g
  rw [Category.assoc, ← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, h,
    Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

theorem restriction_compatible (a b : R) (r : Γ(family a b, ⊤)) :
    forward a (restrictTop (chartIn a b false) r) = backward b (restrictTop (chartIn a b true) r) := by
  have h : leftLeg a ≫ chartIn a b false = rightLeg b ≫ chartIn a b true := pushout.condition
  have hh := congrArg (fun f => restrictTop f r) h
  simpa only [leftLeg, rightLeg, restrict_spec, RingHom.comp_apply] using hh

theorem restriction_constant_compatible (a b : R) (r : Γ(family a b, ⊤)) :
    ((restrictTop (chartIn a b false) r).snd.val).coeff 0 =
      ((restrictTop (chartIn a b true) r).snd.val).coeff 0 := by
  have h := congrArg (fun x : Across R => x.snd.coeff 0) (restriction_compatible a b r)
  change (Polynomial.toLaurent _).coeff 0 = (LaurentPolynomial.invert (Polynomial.toLaurent _)).coeff 0 at h
  rw [LaurentPolynomial.invert_apply, neg_zero, LaurentPolynomial.coeff_toLaurent,
    LaurentPolynomial.coeff_toLaurent] at h
  change ((_ : ℕ →₀ R).mapDomain Nat.castEmbedding) (Nat.castEmbedding 0) =
    ((_ : ℕ →₀ R).mapDomain Nat.castEmbedding) (Nat.castEmbedding 0) at h
  simpa only [Finsupp.mapDomain_apply Nat.castEmbedding.injective, Polynomial.toFinsupp_apply] using h

noncomputable instance familyAlgebra (a b : R) : Algebra R Γ(family a b, ⊤) :=
  (pullTop (projection a b)).toAlgebra

-- Taking the constant coefficient on both charts recovers the intersection ideal.
noncomputable def constantRetract (a b : R) : Γ(family a b, ⊤) →ₗ[R] commonIdeal a b where
  toFun r := ⟨((restrictTop (chartIn a b false) r).snd.val).coeff 0, by
    refine ⟨Ideal.mem_span_singleton.2 (chart_mem.1 (restrictTop (chartIn a b false) r).snd.property), ?_⟩
    rw [restriction_constant_compatible]
    exact Ideal.mem_span_singleton.2 (chart_mem.1 (restrictTop (chartIn a b true) r).snd.property)⟩
  map_add' x y := by
    apply Subtype.ext
    simp [Polynomial.coeff_add]
  map_smul' r x := by
    apply Subtype.ext
    change ((restrictTop (chartIn a b false) ((pullTop (projection a b) r) * x)).snd.val).coeff 0 =
      r * ((restrictTop (chartIn a b false) x).snd.val).coeff 0
    rw [map_mul]
    have he : restrictTop (chartIn a b false) (pullTop (projection a b) r) = algebraMap R (Chart a) r :=
      DFunLike.congr_fun (restrict_pull _ _ _ (chart_projection a b false)) r
    rw [he, TrivSqZeroExt.algebraMap_eq_inl', TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, smul_zero, add_zero]
    change (C r * (restrictTop (chartIn a b false) x).snd.val).coeff 0 = _
    simp

noncomputable def constantInsert (a b : R) : commonIdeal a b →ₗ[R] Γ(family a b, ⊤) where
  toFun r := pullTop (toConstants a b) (TrivSqZeroExt.inr r)
  map_add' x y := by rw [TrivSqZeroExt.inr_add, map_add]
  map_smul' r x := by
    change pullTop (toConstants a b) (TrivSqZeroExt.inr (r • x)) =
      pullTop (projection a b) r * pullTop (toConstants a b) (TrivSqZeroExt.inr x)
    have h := DFunLike.congr_fun ((pull_spec (toConstants a b) (algebraMap R (Constants a b))).symm.trans
      (congrArg pullTop (toConstants_over a b))) r
    rw [← h]
    change pullTop (toConstants a b) _ = pullTop (toConstants a b) (algebraMap R (Constants a b) r) * _
    rw [← map_mul]
    apply congrArg (pullTop (toConstants a b))
    exact (TrivSqZeroExt.inl_mul_inr _ _).symm

theorem const_retract (a b : R) : (constantRetract a b).comp (constantInsert a b) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((restrictTop (chartIn a b false) (pullTop (toConstants a b) (TrivSqZeroExt.inr x))).snd.val).coeff 0 = x.val
  rw [show restrictTop (chartIn a b false) (pullTop (toConstants a b) (TrivSqZeroExt.inr x)) =
      leftConstants a b (TrivSqZeroExt.inr x) from
    DFunLike.congr_fun (restrict_pull _ _ _ (toConstants_l a b)) (TrivSqZeroExt.inr x)]
  exact coeff_C_zero

theorem globals_not_flat {a b : R} (h : ¬ Module.Flat R (commonIdeal a b)) :
    ¬ (pullTop (projection a b)).Flat := by
  intro hf
  let : Module.Flat R Γ(family a b, ⊤) := hf
  exact h (.of_retract (constantInsert a b) (constantRetract a b) (const_retract a b))


theorem overlap_coord (a b : R) : forward a (chartT a) * backward b (chartT b) = 1 := by
  have hf : forward a (chartT a) = TrivSqZeroExt.inl (LaurentPolynomial.T (1 : ℤ)) := by
    simpa using forward_pow a 1
  have hb : backward b (chartT b) = (TrivSqZeroExt.inl (LaurentPolynomial.T (-1 : ℤ)) : Across R) := by
    apply TrivSqZeroExt.ext
    · change LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X) = LaurentPolynomial.T (-1)
      simp
    · change LaurentPolynomial.invert (Polynomial.toLaurent (0 : Polynomial R)) = 0
      simp
  rw [hf, hb, ← TrivSqZeroExt.inl_mul, ← LaurentPolynomial.T_add]
  rw [show (1 : ℤ) + -1 = 0 by omega, LaurentPolynomial.T_zero, TrivSqZeroExt.inl_one]

theorem chart_overlap_factor {A : Type u} [CommRing A] [IsLocalRing A] {a b : R}
    (g : Chart a →+* A) (k : Chart b →+* A)
    (h : specMap g ≫ chartIn a b false = specMap k ≫ chartIn a b true) :
    ∃ θ : Across R →+* A, θ.comp (forward a) = g ∧ θ.comp (backward b) = k := by
  let z := IsLocalRing.closedPoint A
  have hh : chartIn a b false (specMap g z) = chartIn a b true (specMap k z) :=
    congrArg (fun f : Spec (.of A) ⟶ family a b => f z) h
  obtain ⟨q, hq, _⟩ := family_overlap a b hh
  have hr : Set.range (specMap g) ⊆ Set.range (leftLeg a) := by
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map (specMap g).continuous).mem_open
      (IsOpenImmersion.isOpen_range (leftLeg a)) ⟨q, hq⟩
  let l := IsOpenImmersion.lift (leftLeg a) (specMap g) hr
  have hl : l ≫ leftLeg a = specMap g := IsOpenImmersion.lift_fac ..
  have hk : l ≫ rightLeg b = specMap k := by
    apply (cancel_mono (chartIn a b true)).1
    have hc : leftLeg a ≫ chartIn a b false = rightLeg b ≫ chartIn a b true := pushout.condition
    rw [Category.assoc, ← hc, ← Category.assoc, hl, h]
  let θ := (Spec.preimage l).hom
  have hθ : specMap θ = l := Spec.map_preimage l
  refine ⟨θ, specMap_inj ?_, specMap_inj ?_⟩
  · rw [specMap_comp, hθ]
    exact hl
  · rw [specMap_comp, hθ]
    exact hk

theorem family_same_chart {A B : Type u} [CommRing A] [CommRing B] {a b : R} (i : Bool)
    (ψ : A →+* B) (hψ : Function.Injective ψ) (g k : Chart (chartParam a b i) →+* A)
    (h : specMap ψ ≫ specMap g ≫ chartIn a b i = specMap ψ ≫ specMap k ≫ chartIn a b i) : g = k := by
  simp only [← Category.assoc, ← specMap_comp, cancel_mono] at h
  have h' := specMap_inj h
  exact RingHom.ext fun x => hψ (DFunLike.congr_fun h' x)

theorem family_cross_chart {A B : Type u} [CommRing A] [IsDomain A] [CommRing B] [IsLocalRing B]
    {a b : R} (ψ : A →+* B) (hψ : Function.Injective ψ) (β : R →+* A)
    (g : Chart a →+* A) (k : Chart b →+* A)
    (hg : g.comp (algebraMap R (Chart a)) = β) (hk : k.comp (algebraMap R (Chart b)) = β)
    (h : specMap ψ ≫ specMap g ≫ chartIn a b false = specMap ψ ≫ specMap k ≫ chartIn a b true) :
    specMap g ≫ chartIn a b false = specMap k ≫ chartIn a b true := by
  simp only [← Category.assoc, ← specMap_comp] at h
  obtain ⟨θ, hθ1, hθ2⟩ := chart_overlap_factor (ψ.comp g) (ψ.comp k) h
  have hu : g (chartT a) * k (chartT b) = 1 := by
    apply hψ
    have hleft := DFunLike.congr_fun hθ1 (chartT a)
    have hright := DFunLike.congr_fun hθ2 (chartT b)
    change θ (forward a (chartT a)) = ψ (g (chartT a)) at hleft
    change θ (backward b (chartT b)) = ψ (k (chartT b)) at hright
    rw [map_mul, ← hleft, ← hright, ← map_mul, overlap_coord, map_one, map_one]
  let t : Aˣ := ⟨g (chartT a), k (chartT b), hu, by simpa [mul_comm] using hu⟩
  have hG := chartHom_eq_eval g
  have hK := chartHom_eq_eval k
  rw [hg] at hG
  rw [hk] at hK
  calc
    specMap g ≫ chartIn a b false = _ := congrArg (fun f => specMap f ≫ chartIn a b false) hG
    _ = _ := switch_point a b β t
    _ = specMap k ≫ chartIn a b true := congrArg (fun f => specMap f ≫ chartIn a b true) hK.symm

-- Two extensions that use different charts agree on the overlap once both coordinates are units.
theorem projection_valuative_unique (a b : R) : ValuativeCriterion.Uniqueness (projection a b) := by
  intro Q
  constructor
  intro L M
  apply CommSq.LiftStruct.ext
  obtain ⟨i, g, hg⟩ := family_factor L.l
  obtain ⟨j, k, hk⟩ := family_factor M.l
  let β := (Spec.preimage Q.i₂).hom
  let ψ := algebraMap Q.R Q.K
  have hi2 : specMap β = Q.i₂ := Spec.map_preimage Q.i₂
  have hψ := IsFractionRing.injective Q.R Q.K
  have e : specMap ψ ≫ specMap g ≫ chartIn a b i = specMap ψ ≫ specMap k ≫ chartIn a b j := by
    rw [hg, hk, L.fac_left, M.fac_left]
  have hG : g.comp (algebraMap R (Chart (chartParam a b i))) = β := chart_over i g β (by
    rw [← Category.assoc, hg, L.fac_right, hi2])
  have hK : k.comp (algebraMap R (Chart (chartParam a b j))) = β := chart_over j k β (by
    rw [← Category.assoc, hk, M.fac_right, hi2])
  rw [← hg, ← hk]
  cases i <;> cases j
  · rw [family_same_chart false ψ hψ g k e]
  · exact family_cross_chart ψ hψ β g k hG hK e
  · exact (family_cross_chart ψ hψ β k g hK hG e.symm).symm
  · rw [family_same_chart true ψ hψ g k e]

theorem projection_proper (a b : R) : IsProper (projection a b) := by
  let := projection_finiteType a b
  let := projection_quasiCompact a b
  let := projection_quasiSeparated a b
  exact IsProper.of_valuativeCriterion (projection a b)
    (ValuativeCriterion.iff.2 ⟨projection_valuative_exists a b, projection_valuative_unique a b⟩)

end Schemes


open AlgebraicGeometry CategoryTheory

universe w

theorem cusp_counterexample (K : Type w) [Field K] :
    ∃ (R : CommRingCat.{w}) (_ : IsDomain R) (Y : Scheme.{w}) (f : Y ⟶ Spec R),
      AlgebraicGeometry.Flat f ∧ IsProper f ∧
        ¬ RingHom.Flat ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom := by
  let a : Base K := sq
  let b : Base K := cube
  refine ⟨.of (Base K), inferInstance, family a b, projection a b,
    projection_flat (sq_ne (K := K)) (cube_ne (K := K)), projection_proper a b, ?_⟩
  exact globals_not_flat (seam_not_flat (K := K))

end OMA.X_mo_325296

theorem OMA.solution : type_of% @OMA.S_mo_325296.main :=
  OMA.X_mo_325296.cusp_counterexample (ULift ℚ)
