import OMAStatements.S_mo_291956
open OMA.S_mo_291956

private lemma curve_equations {K : Type*} [Field K]
    (hrn : 2 < 6) :
    let φ : MvPolynomial (Fin 6) K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval (fun j => 1 + Polynomial.C (j.succ.val : K) * Polynomial.X)
    chartEquations hrn 2 (fun (j : Fin 7) => (j.val : K)) 0 ⊆
      RingHom.ker φ.toRingHom := by
  classical
  dsimp only
  intro z hz
  obtain ⟨i, rfl⟩ := hz
  let φ : MvPolynomial (Fin 6) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun j => 1 + Polynomial.C (j.succ.val : K) * Polynomial.X)
  let y (j : Fin 7) : MvPolynomial (Fin 6) K :=
    Fin.insertNth (α := fun _ => MvPolynomial (Fin 6) K) (0 : Fin 7) 1 MvPolynomial.X j
  have hy (j : Fin 7) : φ (y j) = 1 + Polynomial.C (j.val : K) * Polynomial.X := by
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [y, φ, Fin.insertNth]
    · simp [y, φ, Fin.insertNth]
  let c (col : Option (Fin 3)) := col.elim i.val
    (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt hrn)))
  let M := (Matrix.of fun (row col : Option (Fin 3)) =>
    match row with
    | some e => (MvPolynomial.C (((c col).val : K))) ^ e.val
    | none => y (c col) ^ 2)
  change φ.toRingHom M.det = 0
  rw [RingHom.map_det φ.toRingHom]
  apply Matrix.det_eq_zero_of_not_linearIndependent_rows
  rw [Fintype.linearIndependent_iff]
  intro hi
  let w : Option (Fin 3) → Polynomial K :=
    fun j => j.elim (-1) (fun l => ![1, 2 * Polynomial.X, Polynomial.X ^ 2] l)
  have he : ∑ j, w j • (φ.toRingHom.mapMatrix M) j = 0 := by
    funext j
    simp [Fintype.sum_option, Fin.sum_univ_three, w, RingHom.mapMatrix_apply,
      M, hy, map_natCast]
    ring
  have := hi w he none
  norm_num [w] at this

private lemma curve_surjective {K : Type*} [Field K] :
      Function.Surjective (MvPolynomial.aeval (R := K)
      (fun j : Fin 6 => 1 + Polynomial.C (j.succ.val : K) * Polynomial.X)) := by
  let f : MvPolynomial (Fin 6) K →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun j => 1 + Polynomial.C (j.succ.val : K) * Polynomial.X)
  let g : Polynomial K →ₐ[K] MvPolynomial (Fin 6) K :=
    Polynomial.aeval (MvPolynomial.X 0 - 1)
  have h : f.comp g = AlgHom.id K (Polynomial K) := by
    apply Polynomial.algHom_ext
    simp [f, g, show (Fin.succ (0 : Fin 6)).val = 1 by rfl]
  intro p
  exact ⟨g p, DFunLike.congr_fun h p⟩
open Polynomial

private lemma poly_coord {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) :
    Polynomial.aeval (e RatFunc.X) = e.toAlgHom.comp (Algebra.algHom K (Polynomial K) (RatFunc K)) := by
  apply Polynomial.algHom_ext
  simp only [aeval_X, AlgHom.comp_apply, AlgEquiv.coe_algHom]
  change e RatFunc.X = e (algebraMap (Polynomial K) (RatFunc K) X)
  rw [RatFunc.algebraMap_X]

private lemma rat_map {K F : Type*} [Field K] [Field F]
    [Algebra K F] (e : RatFunc K ≃ₐ[K] F) (z : F) :
    ∃ p q : Polynomial K, q ≠ 0 ∧
      z = Polynomial.aeval (e RatFunc.X) p / Polynomial.aeval (e RatFunc.X) q := by
  obtain ⟨w, rfl⟩ := e.surjective z
  induction w using RatFunc.induction_on with
  | _ p q hq =>
    exact ⟨p, q, hq, by simp [poly_coord] <;> rfl⟩

private lemma deriv_poly {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) (p : Polynomial K) :
    D (Polynomial.aeval x p) = Polynomial.aeval x (derivative p) * D x := by
  induction p using Polynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, D.leibniz, derivative_mul]
    simp only [map_add, derivative_X, mul_one, ← map_mul, ih, aeval_X, smul_eq_mul]
    simp only [map_mul, aeval_X]
    ring

private lemma curve_deriv_inv {K F : Type*} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) (hx : x ≠ 0) :
    D x⁻¹ = -(x⁻¹ * x⁻¹) * D x := by
  have h := D.leibniz x x⁻¹
  rw [mul_inv_cancel₀ hx, D.map_one_eq_zero] at h
  simp only [smul_eq_mul] at h
  calc
    D x⁻¹ = x⁻¹ * (x * D x⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul]
    _ = -(x⁻¹ * x⁻¹) * D x := by
      rw [show x * D x⁻¹ = -(x⁻¹ * D x) by linear_combination -h]
      ring

private lemma deriv_eval_injective {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) :
    Function.Injective (fun D : Derivation K F F => D (e RatFunc.X)) := by
  intro D E he
  apply Derivation.ext
  intro z
  obtain ⟨p, q, hq, rfl⟩ := rat_map e z
  have hn : Polynomial.aeval (e RatFunc.X) q ≠ 0 := by
    rw [poly_coord]
    intro h
    apply hq
    change e (algebraMap (Polynomial K) (RatFunc K) q) = 0 at h
    have h0 : e (algebraMap (Polynomial K) (RatFunc K) (0 : Polynomial K)) = 0 := by rw [map_zero, map_zero]
    exact IsFractionRing.injective (Polynomial K) (RatFunc K) (e.injective (h.trans h0.symm))
  simp only [div_eq_mul_inv, Derivation.leibniz, curve_deriv_inv _ _ hn, deriv_poly, he]

set_option maxHeartbeats 1500000 in
private lemma deriv_nonzero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) :
    ∃ D : Derivation K F F, D (e RatFunc.X) = 1 := by
  let v : TrivSqZeroExt F F := ⟨e RatFunc.X, 1⟩
  let f : Polynomial K →ₐ[K] TrivSqZeroExt F F := Polynomial.aeval v
  have hfX : f X = v := Polynomial.aeval_X v
  have hf : (TrivSqZeroExt.fstHom K F F).comp f =
      e.toAlgHom.comp (Algebra.algHom K (Polynomial K) (RatFunc K)) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, hfX]
    change e RatFunc.X = e (algebraMap (Polynomial K) (RatFunc K) X)
    rw [RatFunc.algebraMap_X]
  have hu (q : nonZeroDivisors (Polynomial K)) : IsUnit (f q) := by
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (((TrivSqZeroExt.fstHom K F F).comp f) q)
    rw [hf]
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply nonZeroDivisors.ne_zero q.property
    change e (algebraMap (Polynomial K) (RatFunc K) (q : Polynomial K)) = 0 at h
    have h0 : e (algebraMap (Polynomial K) (RatFunc K) (0 : Polynomial K)) = 0 := by rw [map_zero, map_zero]
    exact IsFractionRing.injective (Polynomial K) (RatFunc K) (e.injective (h.trans h0.symm))
  let g : RatFunc K →+* TrivSqZeroExt F F := IsLocalization.lift (g := f.toRingHom) hu
  have hg (p : Polynomial K) : g (algebraMap (Polynomial K) (RatFunc K) p) = f p :=
    IsLocalization.lift_eq _ _
  have hfst : (TrivSqZeroExt.fstHom K F F).toRingHom.comp g = e.toRingEquiv.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial K))
    apply RingHom.ext
    intro p
    change (g (algebraMap (Polynomial K) (RatFunc K) p)).fst = e (algebraMap (Polynomial K) (RatFunc K) p)
    rw [hg]
    exact DFunLike.congr_fun hf p
  let h := g.comp e.symm.toRingEquiv.toRingHom
  have h1 (z : F) : (h z).fst = z := by
    have hh := DFunLike.congr_fun hfst (e.symm z)
    simpa [h] using hh
  have hc (a : K) : h (algebraMap K F a) = algebraMap K (TrivSqZeroExt F F) a := by
    change g (e.symm (algebraMap K F a)) = _
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) a, hg]
    exact f.commutes a
  let D : Derivation K F F :=
    { toLinearMap :=
        { toFun := fun z => (h z).snd
          map_add' := by intro x y; rw [map_add]; rfl
          map_smul' := by
            intro a z
            rw [Algebra.smul_def, RingHom.map_mul, hc]
            have hca : algebraMap K (TrivSqZeroExt F F) a = TrivSqZeroExt.inl (algebraMap K F a) := rfl
            rw [hca, TrivSqZeroExt.snd_mul]
            simp [Algebra.smul_def] }
      map_one_eq_zero' := by change (h 1).snd = 0; rw [map_one]; rfl
      leibniz' := by
        intro x y
        change (h (x * y)).snd = x • (h y).snd + y • (h x).snd
        rw [map_mul]
        simp [TrivSqZeroExt.snd_mul, h1, smul_eq_mul, add_comm, mul_comm] }
  refine ⟨D, ?_⟩
  change (g (e.symm (e RatFunc.X))).snd = 1
  rw [e.symm_apply_apply, ← RatFunc.algebraMap_X, hg]
  rw [hfX]
  rfl

private lemma deriv_finrank {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) {d : ℕ}
    (B : Module.Basis (Fin d) F (Derivation K F F)) : d = 1 := by
  obtain ⟨D, hD⟩ := deriv_nonzero e
  let L : Derivation K F F →ₗ[F] F :=
    { toFun := fun E => E (e RatFunc.X)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he : Function.Bijective L :=
    ⟨deriv_eval_injective e, fun x => ⟨x • D, by change x * D (e RatFunc.X) = x; rw [hD, mul_one]⟩⟩
  have h := (LinearEquiv.ofBijective L he).finrank_eq
  simpa [Module.finrank_eq_card_basis B] using h
open scoped Pointwise

private lemma rat_hom_ext {K F : Type*} [Field K] [Field F] [Algebra K F]
    {f g : RatFunc K →ₐ[K] F} (h : f RatFunc.X = g RatFunc.X) : f = g := by
  apply IsLocalization.algHom_ext (nonZeroDivisors (Polynomial K))
  apply Polynomial.algHom_ext
  change f (algebraMap (Polynomial K) (RatFunc K) X) = g (algebraMap (Polynomial K) (RatFunc K) X)
  simpa only [RatFunc.algebraMap_X] using h

private lemma rat_flip {K : Type*} [Field K] :
    ∃ e : RatFunc K ≃ₐ[K] RatFunc K, e RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ := by
  have ht : Transcendental K ((RatFunc.X : RatFunc K)⁻¹) := by
    intro h
    exact RatFunc.transcendental_X (by simpa using h.inv)
  let f : RatFunc K →ₐ[K] RatFunc K :=
    IsFractionRing.liftAlgHom (transcendental_iff_injective.mp ht)
  have hf : f RatFunc.X = RatFunc.X⁻¹ := by
    have hl (p : Polynomial K) : f (algebraMap (Polynomial K) (RatFunc K) p) =
        Polynomial.aeval (R := K) ((RatFunc.X : RatFunc K)⁻¹) p := by
      change IsFractionRing.liftAlgHom _ (algebraMap (Polynomial K) (RatFunc K) p) = _
      rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
      rfl
    simpa only [RatFunc.algebraMap_X, aeval_X] using hl X
  have hff : f.comp f = AlgHom.id K (RatFunc K) := by
    apply rat_hom_ext
    simp [hf]
  have hh (z : RatFunc K) : f (f z) = z := DFunLike.congr_fun hff z
  exact ⟨AlgEquiv.ofBijective f ⟨Function.LeftInverse.injective hh, Function.RightInverse.surjective hh⟩, hf⟩

private lemma chart_reg {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) (D : Fin 1 → Derivation K F F) (m : ℕ) (z : F)
    (hz : IsRegularPluriform D m z) :
    ∃ p : Polynomial K, z = Polynomial.aeval (e RatFunc.X) p * D 0 (e RatFunc.X) ^ m := by
  let x := e RatFunc.X
  let A := (Polynomial.aeval (R := K) x).range
  have hinj : Function.Injective (Polynomial.aeval (R := K) x) := by
    rw [show Polynomial.aeval (R := K) x = _ from poly_coord e]
    exact e.injective.comp (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have hs : Algebra.Smooth K A := by
    letI : Algebra.Smooth K (MvPolynomial Unit K) := ⟨inferInstance, inferInstance⟩
    letI : Algebra.Smooth K (Polynomial K) :=
      Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv K Unit)
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofInjective _ hinj)
  have hF : IsFractionRing A F := by
    apply IsFractionRing.of_field
    intro w
    obtain ⟨p, q, -, hpq⟩ := rat_map e w
    exact ⟨⟨_, ⟨p, rfl⟩⟩, ⟨_, ⟨q, rfl⟩⟩, hpq⟩
  have h := hz A ⟨hs, hF⟩
  let u := D 0 x
  have hle : Submodule.span A (Set.range fun v : Fin 1 → A =>
      Matrix.det (Matrix.of fun i j => D i (v j : F))) ≤ Submodule.span A {u} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change (Matrix.of (fun i j => D i (v j : F)) : Matrix (Fin 1) (Fin 1) F).det ∈ _
    rw [Matrix.det_fin_one, Matrix.of_apply]
    obtain ⟨p, hp⟩ := (v 0).property
    change Polynomial.aeval x p = (v 0 : F) at hp
    rw [← hp, deriv_poly]
    exact Submodule.mem_span_singleton.mpr ⟨⟨_, ⟨p.derivative, rfl⟩⟩, rfl⟩
  have hpow (l : ℕ) : Submodule.span A ({u} : Set F) ^ l = Submodule.span A {u ^ l} := by
    induction l with
    | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
    | succ l ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_succ]
  have hz' := (pow_le_pow_left' hle m) h
  rw [hpow] at hz'
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hz'
  obtain ⟨p, hp⟩ := a.property
  exact ⟨p, ha.symm.trans (congrArg (fun y : F => y * u ^ m) hp.symm)⟩

private lemma degree_inv_poly {K : Type*} [Field K] (p : Polynomial K) :
    (Polynomial.aeval ((RatFunc.X : RatFunc K)⁻¹) p).intDegree ≤ 0 := by
  let x := (RatFunc.X : RatFunc K)⁻¹
  have ha (a : K) : (algebraMap K (RatFunc K) a).intDegree = 0 := RatFunc.intDegree_C a
  induction p using Polynomial.induction_on with
  | C a => simpa only [aeval_C] using (ha a).le
  | add p q hp hq =>
    rw [map_add]
    by_cases hqz : Polynomial.aeval x q = 0
    · change (Polynomial.aeval x p + Polynomial.aeval x q).intDegree ≤ 0
      simpa [hqz] using hp
    by_cases hz : Polynomial.aeval x p + Polynomial.aeval x q = 0
    · change (Polynomial.aeval x p + Polynomial.aeval x q).intDegree ≤ 0
      simp [hz]
    exact (RatFunc.intDegree_add_le hqz hz).trans (max_le hp hq)
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    change (Polynomial.aeval x (C a * X ^ n) * x).intDegree ≤ 0
    by_cases hz : Polynomial.aeval x (C a * X ^ n) = 0
    · simp [hz]
    rw [RatFunc.intDegree_mul hz (inv_ne_zero RatFunc.X_ne_zero)]
    have hx : x.intDegree = -1 := by simp [x, RatFunc.intDegree_inv, RatFunc.intDegree_X]
    rw [hx]
    change (Polynomial.aeval x (C a * X ^ n)).intDegree ≤ 0 at ih
    omega

private lemma degree_pow {K : Type*} [Field K] {z : RatFunc K} (hz : z ≠ 0) (m : ℕ) :
    (z ^ m).intDegree = (m : ℤ) * z.intDegree := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hz) hz, ih, Nat.cast_succ, add_mul, one_mul]

set_option maxHeartbeats 1000000 in
private lemma rat_not_gt {K F : Type*} [Field K] [Field F] [Algebra K F]
    (e : RatFunc K ≃ₐ[K] F) : ¬ IsOfGeneralType K F := by
  rintro ⟨d, D, m, hm, z, v, hz, hr, -⟩
  have hd := deriv_finrank e D
  subst d
  let x := e RatFunc.X
  have hx : x ≠ 0 := (map_ne_zero e).2 RatFunc.X_ne_zero
  have hD : D 0 x ≠ 0 := by
    intro h
    apply D.ne_zero 0
    exact deriv_eval_injective e (by simpa [x] using h)
  obtain ⟨f, hf⟩ := rat_flip (K := K)
  obtain ⟨p, hp⟩ := chart_reg e (fun j => D j) m z hr
  obtain ⟨q, hq⟩ := chart_reg (f.trans e) (fun j => D j) m z hr
  change z = Polynomial.aeval x p * D 0 x ^ m at hp
  change z = Polynomial.aeval (e (f RatFunc.X)) q * D 0 (e (f RatFunc.X)) ^ m at hq
  rw [hf, show e ((RatFunc.X : RatFunc K)⁻¹) = x⁻¹ from map_inv₀ e _, curve_deriv_inv _ _ hx, mul_pow] at hq
  have he : Polynomial.aeval x p = Polynomial.aeval x⁻¹ q * (-(x⁻¹ * x⁻¹)) ^ m := by
    apply mul_right_cancel₀ (pow_ne_zero m hD)
    rw [mul_assoc, ← hq, ← hp]
  have hne : Polynomial.aeval (R := K) x p ≠ 0 := by
    intro h
    exact hz (by simp [hp, h])
  have he' := congrArg e.symm he
  have hcomm (y : RatFunc K) :
      e.symm.toAlgHom.comp (Polynomial.aeval (e y)) = Polynomial.aeval y := by
    apply Polynomial.algHom_ext
    simp
  have hh (y : RatFunc K) (p : Polynomial K) :
      e.symm (Polynomial.aeval (e y) p) = Polynomial.aeval y p := DFunLike.congr_fun (hcomm y) p
  have hne' : Polynomial.aeval (R := K) (RatFunc.X : RatFunc K) p ≠ 0 := by
    rw [← hh]
    exact (map_ne_zero e.symm).2 hne
  have H : Polynomial.aeval (R := K) (RatFunc.X : RatFunc K) p =
      Polynomial.aeval ((RatFunc.X : RatFunc K)⁻¹) q * (-((RatFunc.X : RatFunc K)⁻¹ * RatFunc.X⁻¹)) ^ m := by
    have hv : e.symm (Polynomial.aeval x⁻¹ q) = Polynomial.aeval ((RatFunc.X : RatFunc K)⁻¹) q := by
      rw [← hh]
      rw [map_inv₀ e]
    have hw : e.symm x = RatFunc.X := e.symm_apply_apply _
    have hp' : e.symm (Polynomial.aeval x p) = Polynomial.aeval (R := K) (RatFunc.X : RatFunc K) p := hh _ _
    simpa only [hp', map_mul, map_pow, hv, map_neg, map_inv₀, hw] using he'
  let u := -((RatFunc.X : RatFunc K)⁻¹ * RatFunc.X⁻¹)
  have hu : u ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero RatFunc.X_ne_zero) (inv_ne_zero RatFunc.X_ne_zero))
  have hqne : Polynomial.aeval ((RatFunc.X : RatFunc K)⁻¹) q ≠ 0 := by
    intro h
    exact hne' (H.trans (by rw [h, zero_mul]))
  have hdeg := congrArg RatFunc.intDegree H
  change (Polynomial.aeval (R := K) (RatFunc.X : RatFunc K) p).intDegree =
    (Polynomial.aeval ((RatFunc.X : RatFunc K)⁻¹) q * u ^ m).intDegree at hdeg
  rw [RatFunc.intDegree_mul hqne (pow_ne_zero _ hu), degree_pow hu] at hdeg
  have hdu : u.intDegree = -2 := by
    have hn : (RatFunc.X : RatFunc K)⁻¹ ≠ 0 := inv_ne_zero RatFunc.X_ne_zero
    dsimp only [u]
    rw [RatFunc.intDegree_neg, RatFunc.intDegree_mul hn hn, RatFunc.intDegree_inv, RatFunc.intDegree_X]
    norm_num
  have hpos : 0 ≤ (Polynomial.aeval (R := K) (RatFunc.X : RatFunc K) p).intDegree := by
    rw [← show (AlgEquiv.refl : RatFunc K ≃ₐ[K] RatFunc K) RatFunc.X = RatFunc.X from rfl, poly_coord]
    change 0 ≤ ((algebraMap (Polynomial K) (RatFunc K)) p).intDegree
    rw [RatFunc.intDegree_polynomial]
    exact Int.natCast_nonneg _
  rw [hdu] at hdeg
  have hneg := degree_inv_poly q
  omega
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291956.main) := by
  intro H
  let k := ULift ℚ
  letI : CharZero k := ⟨by
    intro a b h
    have h' := congrArg ULift.down h
    exact (Nat.cast_injective (R := ℚ)) h'⟩
  let K := AlgebraicClosure k
  let P := MvPolynomial (Fin 6) K
  let φ : P →ₐ[K] Polynomial K :=
    MvPolynomial.aeval (fun j => 1 + Polynomial.C (j.succ.val : K) * Polynomial.X)
  let I : Ideal P := RingHom.ker φ.toRingHom
  letI : I.IsPrime := RingHom.ker_isPrime φ.toRingHom
  let Q := P ⧸ I
  let F := FractionRing Q
  let E : Q ≃+* Polynomial K :=
    RingHom.quotientKerEquivOfSurjective (f := φ.toRingHom) curve_surjective
  let e : Q ≃ₐ[K] Polynomial K :=
    { E with
      commutes' := by
        intro a
        change E (Ideal.Quotient.mk I (algebraMap K P a)) = _
        exact φ.commutes a }
  let f := (Algebra.algHom K (Polynomial K) (RatFunc K)).comp e.toAlgHom
  have hf : Function.Injective f :=
    (IsFractionRing.injective (Polynomial K) (RatFunc K)).comp e.injective
  let g : F →ₐ[K] RatFunc K := IsFractionRing.liftAlgHom hf
  have hg (p : Q) : g (algebraMap Q F p) = (algebraMap (Polynomial K) (RatFunc K)) (e p) := by
    change IsFractionRing.liftAlgHom hf (algebraMap Q F p) = _
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have hs : Function.Surjective g := by
    intro w
    induction w using RatFunc.induction_on with
    | _ p q hq =>
      exact ⟨algebraMap Q F (e.symm p) / algebraMap Q F (e.symm q), by simp [hg]⟩
  let E' : F ≃ₐ[K] RatFunc K := AlgEquiv.ofBijective g ⟨g.injective, hs⟩
  apply rat_not_gt E'.symm
  have hrn : 2 < 6 := by decide
  have hinj : Function.Injective (fun j : Fin 7 => (j.val : k)) := by
    intro j l h
    apply Fin.ext
    exact (Nat.cast_injective (R := k)) h
  have hb : (fun j : Fin 7 => algebraMap k K (j.val : k)) = fun j => (j.val : K) := by
    funext j
    exact map_natCast (algebraMap k K) j.val
  exact H k 2 2 6 (by decide) (by decide) hrn (by decide)
    (fun j : Fin 7 => (j.val : k)) hinj 0 I
    (by
      change chartEquations hrn 2 (fun j : Fin 7 => algebraMap k K (j.val : k)) 0 ⊆ (I : Set P)
      rw [hb]
      exact curve_equations (K := K) hrn)
