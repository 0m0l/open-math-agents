import OMAStatements.S_mo_466134

/-!
# Disproof of mo-466134

We show that for `K = ℂ` and `d = 1`, `Ext^1(const ℚ, multQFunctor ℂ 1)` in
`FieldExt ℂ 1 ⥤ ModuleCat.{0} ℚ` is nontrivial.

Specifically:
1. Every morphism `ψ : F₁ ⟶ F₂` in `FieldExt ℂ 1` has positive finite degree `deg ψ`,
   so `v2Deg ψ := ((deg ψ).factorization 2 : ℚ)` is additive under composition, giving a
   1-cocycle `cocycle ψ := v2Deg ψ ⊗ₜ Additive.ofMul (twoUnit F₂)` and a short exact sequence
   `0 → multQFunctor ℂ 1 → extFunctor → const ℚ → 0` in `FieldExt ℂ 1 ⥤ ModuleCat.{0} ℚ`.
2. If `Ext^1(const ℚ, multQFunctor ℂ 1)` is subsingleton, the covariant long exact sequence
   of `Ext` produces a section `s : const ℚ ⟶ extFunctor` splitting `piNat`.
3. Evaluating naturality of `s` on `F0 = ℂ(X)` and the degree-2 endomorphism `ψ : X ↦ X²`
   yields `β = (multQFunctor ℂ 1).map ψ β + 1 ⊗ₜ ofMul 2`.
4. The leading-coefficient log functional `Φ(q ⊗ₜ u) = q * log ‖lc(u)‖` on
   `ℚ ⊗_ℤ Additive ℂ(X)ˣ` is `ψ`-invariant (since `lc(p(X²)) = lc(p)`) and sends
   `1 ⊗ₜ ofMul 2` to `log 2 ≠ 0`, contradiction.
-/

namespace OMA.MO466134Proof

open CategoryTheory TensorProduct Polynomial
open OMA.S_mo_466134

/-! ### Part 1: Degree cocycle and the short exact sequence in `Fun(ℱ_1, Vect_ℚ)` -/

private def MidCarrier (F : FieldExt ℂ 1) : Type := F.carrier
private def TgtCarrier (F : FieldExt ℂ 1) : Type := F.carrier

private instance (F : FieldExt ℂ 1) : Field (MidCarrier F) := F.field
private instance (F : FieldExt ℂ 1) : Field (TgtCarrier F) := F.field

private noncomputable def toMidRingHom {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) :
    F₁.carrier →+* MidCarrier F₂ where
  toFun := ψ.hom
  map_one' := ψ.hom.map_one
  map_mul' := ψ.hom.map_mul
  map_zero' := ψ.hom.map_zero
  map_add' := ψ.hom.map_add

private noncomputable def toTgtRingHom {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) :
    F₁.carrier →+* TgtCarrier F₂ where
  toFun := ψ.hom
  map_one' := ψ.hom.map_one
  map_mul' := ψ.hom.map_mul
  map_zero' := ψ.hom.map_zero
  map_add' := ψ.hom.map_add

private noncomputable def midToTgtRingHom {F₂ F₃ : FieldExt ℂ 1} (φ : F₂ ⟶ F₃) :
    MidCarrier F₂ →+* TgtCarrier F₃ where
  toFun := φ.hom
  map_one' := φ.hom.map_one
  map_mul' := φ.hom.map_mul
  map_zero' := φ.hom.map_zero
  map_add' := φ.hom.map_add

private lemma finite_transfer {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    (m₁ : Module R M) (m₂ : Module R N) (h : @Module.Finite R M _ _ m₁)
    (e : M ≃ N)
    (hadd : ∀ x y, e (x + y) = e x + e y)
    (hsmul : ∀ (r : R) (x : M), e (m₁.smul r x) = m₂.smul r (e x)) :
    @Module.Finite R N _ _ m₂ := by
  let _ := m₁
  let _ := m₂
  have _ := h
  exact Module.Finite.equiv
    { toEquiv := e
      map_add' := hadd
      map_smul' := hsmul }

private noncomputable def homDeg {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) : ℕ :=
  letI : Algebra F₁.carrier (TgtCarrier F₂) := (toTgtRingHom ψ).toAlgebra
  Module.finrank F₁.carrier (TgtCarrier F₂)

private lemma homDeg_pos {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) : 0 < homDeg ψ := by
  unfold homDeg
  let _ : Algebra F₁.carrier (TgtCarrier F₂) := (toTgtRingHom ψ).toAlgebra
  have hfin : @Module.Finite F₁.carrier F₂.carrier _ _ ψ.hom.toRingHom.toAlgebra.toModule :=
    ψ.finite
  have _ : FiniteDimensional F₁.carrier (TgtCarrier F₂) :=
    finite_transfer ψ.hom.toRingHom.toAlgebra.toModule (toTgtRingHom ψ).toAlgebra.toModule hfin
      (Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl)
  exact Module.finrank_pos

private lemma homDeg_ne_zero {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) : homDeg ψ ≠ 0 :=
  (homDeg_pos ψ).ne'

private lemma homDeg_id (F : FieldExt ℂ 1) : homDeg (𝟙 F) = 1 := by
  unfold homDeg
  let _ : Algebra F.carrier (TgtCarrier F) := (toTgtRingHom (𝟙 F)).toAlgebra
  let e : F.carrier ≃ₗ[F.carrier] TgtCarrier F :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq, Module.finrank_self]

private lemma homDeg_comp {F₁ F₂ F₃ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) (φ : F₂ ⟶ F₃) :
    homDeg (ψ ≫ φ) = homDeg ψ * homDeg φ := by
  unfold homDeg
  let _ : Algebra F₁.carrier (MidCarrier F₂) := (toMidRingHom ψ).toAlgebra
  let _ : Algebra (MidCarrier F₂) (TgtCarrier F₃) := (midToTgtRingHom φ).toAlgebra
  let _ : Algebra F₁.carrier (TgtCarrier F₃) := (toTgtRingHom (ψ ≫ φ)).toAlgebra
  have _ : IsScalarTower F₁.carrier (MidCarrier F₂) (TgtCarrier F₃) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfin1 : @Module.Finite F₁.carrier F₂.carrier _ _ ψ.hom.toRingHom.toAlgebra.toModule :=
    ψ.finite
  have hfin2 : @Module.Finite F₂.carrier F₃.carrier _ _ φ.hom.toRingHom.toAlgebra.toModule :=
    φ.finite
  have _ : FiniteDimensional F₁.carrier (MidCarrier F₂) :=
    finite_transfer ψ.hom.toRingHom.toAlgebra.toModule (toMidRingHom ψ).toAlgebra.toModule hfin1
      (Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl)
  have _ : FiniteDimensional (MidCarrier F₂) (TgtCarrier F₃) :=
    finite_transfer (R := MidCarrier F₂)
      φ.hom.toRingHom.toAlgebra.toModule (midToTgtRingHom φ).toAlgebra.toModule hfin2
      (Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl)
  have h1 :
      @Module.finrank F₁.carrier (MidCarrier F₂) _ _ (toMidRingHom ψ).toAlgebra.toModule =
        @Module.finrank F₁.carrier (TgtCarrier F₂) _ _ (toTgtRingHom ψ).toAlgebra.toModule := by
    let _ : Algebra F₁.carrier (TgtCarrier F₂) := (toTgtRingHom ψ).toAlgebra
    let e : MidCarrier F₂ ≃ₗ[F₁.carrier] TgtCarrier F₂ :=
      { toFun := id
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have h2 :
      @Module.finrank (MidCarrier F₂) (TgtCarrier F₃) _ _ (midToTgtRingHom φ).toAlgebra.toModule =
        @Module.finrank F₂.carrier (TgtCarrier F₃) _ _ (toTgtRingHom φ).toAlgebra.toModule := by
    rfl
  have hmul :
      Module.finrank F₁.carrier (MidCarrier F₂) *
          Module.finrank (MidCarrier F₂) (TgtCarrier F₃) =
        Module.finrank F₁.carrier (TgtCarrier F₃) :=
    Module.finrank_mul_finrank F₁.carrier (MidCarrier F₂) (TgtCarrier F₃)
  rw [← hmul, h1, h2]

private noncomputable def v2Deg {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) : ℚ :=
  ((homDeg ψ).factorization 2 : ℚ)

private lemma v2Deg_id (F : FieldExt ℂ 1) : v2Deg (𝟙 F) = 0 := by
  simp [v2Deg, homDeg_id]

private lemma v2Deg_comp {F₁ F₂ F₃ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) (φ : F₂ ⟶ F₃) :
    v2Deg (ψ ≫ φ) = v2Deg ψ + v2Deg φ := by
  unfold v2Deg
  rw [homDeg_comp, Nat.factorization_mul (homDeg_ne_zero ψ) (homDeg_ne_zero φ)]
  simp

private noncomputable def cTwo : ℂˣ := Units.mk0 (2 : ℂ) (by norm_num)

private noncomputable def twoUnit (F : FieldExt ℂ 1) : F.carrierˣ :=
  Units.map (algebraMap ℂ F.carrier).toMonoidHom cTwo

private lemma map_twoUnit {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) :
    Units.map ψ.hom.toMonoidHom (twoUnit F₁) = twoUnit F₂ := by
  ext
  change ψ.hom (algebraMap ℂ F₁.carrier 2) = algebraMap ℂ F₂.carrier 2
  exact ψ.hom.commutes 2

private noncomputable def cocycle {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) :
    (multQFunctor ℂ 1).obj F₂ :=
  v2Deg ψ ⊗ₜ[ℤ] Additive.ofMul (twoUnit F₂)

private lemma cocycle_id (F : FieldExt ℂ 1) : cocycle (𝟙 F) = 0 := by
  change v2Deg (𝟙 F) ⊗ₜ[ℤ] Additive.ofMul (twoUnit F) = 0
  simp [v2Deg_id]

private lemma multQ_map_tmul {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂)
    (q : ℚ) (u : F₁.carrierˣ) :
    ((multQFunctor ℂ 1).map ψ) (q ⊗ₜ[ℤ] Additive.ofMul u) =
      (q ⊗ₜ[ℤ] Additive.ofMul (Units.map ψ.hom.toMonoidHom u) : (multQFunctor ℂ 1).obj F₂) := by
  change (((MonoidHom.toAdditive
    (Units.map ψ.hom.toMonoidHom)).toIntLinearMap.baseChange ℚ)
      (q ⊗ₜ[ℤ] Additive.ofMul u)) = _
  rw [LinearMap.baseChange_tmul]
  rfl

private lemma cocycle_comp {F₁ F₂ F₃ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) (φ : F₂ ⟶ F₃) :
    ((multQFunctor ℂ 1).map φ) (cocycle ψ) + cocycle φ = cocycle (ψ ≫ φ) := by
  unfold cocycle
  rw [multQ_map_tmul, map_twoUnit]
  change (v2Deg ψ ⊗ₜ[ℤ] Additive.ofMul (twoUnit F₃) +
    v2Deg φ ⊗ₜ[ℤ] Additive.ofMul (twoUnit F₃) : ℚ ⊗[ℤ] Additive F₃.carrierˣ) =
    v2Deg (ψ ≫ φ) ⊗ₜ[ℤ] Additive.ofMul (twoUnit F₃)
  rw [← TensorProduct.add_tmul, v2Deg_comp]

private noncomputable def extMapLin {F₁ F₂ : FieldExt ℂ 1} (ψ : F₁ ⟶ F₂) :
    (((multQFunctor ℂ 1).obj F₁) × ℚ) →ₗ[ℚ] (((multQFunctor ℂ 1).obj F₂) × ℚ) where
  toFun p := (((multQFunctor ℂ 1).map ψ).hom p.1 + p.2 • cocycle ψ, p.2)
  map_add' p₁ p₂ := by
    apply Prod.ext
    · simp only [Prod.fst_add, map_add, Prod.snd_add, add_smul]
      abel
    · rfl
  map_smul' r p := by
    apply Prod.ext
    · simp only [Prod.smul_fst, map_smul, Prod.smul_snd, smul_add, smul_eq_mul, mul_smul,
        RingHom.id_apply]
    · rfl

private noncomputable def extFunctor : FieldExt ℂ 1 ⥤ ModuleCat.{0} ℚ where
  obj F := ModuleCat.of ℚ (((multQFunctor ℂ 1).obj F) × ℚ)
  map ψ := ModuleCat.ofHom (extMapLin ψ)
  map_id F := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change (((multQFunctor ℂ 1).map (𝟙 F)).hom p.1 + p.2 • cocycle (𝟙 F)) = p.1
      rw [(multQFunctor ℂ 1).map_id, cocycle_id]
      simp
    · rfl
  map_comp ψ φ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Prod.ext
    · change (((multQFunctor ℂ 1).map (ψ ≫ φ)).hom p.1 + p.2 • cocycle (ψ ≫ φ)) =
        ((multQFunctor ℂ 1).map φ).hom (((multQFunctor ℂ 1).map ψ).hom p.1 + p.2 • cocycle ψ) +
          p.2 • cocycle φ
      rw [(multQFunctor ℂ 1).map_comp, map_add, map_smul, ← cocycle_comp, smul_add]
      change (((multQFunctor ℂ 1).map φ).hom (((multQFunctor ℂ 1).map ψ).hom p.1) +
        (p.2 • ((multQFunctor ℂ 1).map φ).hom (cocycle ψ) + p.2 • cocycle φ)) = _
      abel
    · rfl

private noncomputable def iotaNat : multQFunctor ℂ 1 ⟶ extFunctor where
  app F := ModuleCat.ofHom (LinearMap.inl ℚ ((multQFunctor ℂ 1).obj F) ℚ)
  naturality F₁ F₂ ψ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change ((multQFunctor ℂ 1).map ψ).hom x =
        ((multQFunctor ℂ 1).map ψ).hom x + (0 : ℚ) • cocycle ψ
      simp
    · rfl

private noncomputable def piNat :
    extFunctor ⟶ (Functor.const (FieldExt ℂ 1)).obj (ModuleCat.of ℚ ℚ) where
  app F := ModuleCat.ofHom (LinearMap.snd ℚ ((multQFunctor ℂ 1).obj F) ℚ)
  naturality F₁ F₂ ψ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    rfl

private noncomputable def extShortComplex :
    ShortComplex (FieldExt ℂ 1 ⥤ ModuleCat.{0} ℚ) :=
  ShortComplex.mk iotaNat piNat (by
    apply NatTrans.ext
    funext F
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

private lemma extShortComplex_shortExact : extShortComplex.ShortExact := by
  have _ : ∀ F, Mono (extShortComplex.f.app F) := fun F =>
    (ModuleCat.mono_iff_injective _).mpr fun x y h => congrArg Prod.fst h
  have _ : ∀ F, Epi (extShortComplex.g.app F) := fun F =>
    (ModuleCat.epi_iff_surjective _).mpr fun q => ⟨(0, q), rfl⟩
  have _ : Mono extShortComplex.f := NatTrans.mono_of_mono_app extShortComplex.f
  have _ : Epi extShortComplex.g := NatTrans.epi_of_epi_app extShortComplex.g
  refine ShortComplex.ShortExact.mk' ?_ inferInstance inferInstance
  rw [extShortComplex.leftHomologyData.exact_iff, Limits.IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext F
  have hF : (extShortComplex.map ((evaluation _ _).obj F)).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro p hp
    exact ⟨p.1, Prod.ext rfl hp.symm⟩
  have hzero : Limits.IsZero (extShortComplex.leftHomologyData.H.obj F) :=
    (extShortComplex.leftHomologyData.exact_map_iff ((evaluation _ _).obj F)).mp hF
  exact hzero.eq_of_src _ _

/-! ### Part 2: The rational function field `ℂ(X)` and the squaring endomorphism `X ↦ X²` -/

private lemma ratFunc_isAlgebraic_over_poly : Algebra.IsAlgebraic ℂ[X] (RatFunc ℂ) := by
  constructor
  intro x
  refine ⟨Polynomial.C x.denom * Polynomial.X - Polynomial.C x.num, ?_, ?_⟩
  · intro h0
    have hc : (Polynomial.C x.denom * Polynomial.X - Polynomial.C x.num).coeff 1 = 0 := by
      rw [h0, Polynomial.coeff_zero]
    simp [Polynomial.coeff_sub, Polynomial.coeff_C] at hc
    exact x.denom_ne_zero hc
  · simp only [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    have hd : algebraMap ℂ[X] (RatFunc ℂ) x.denom ≠ 0 :=
      RatFunc.algebraMap_ne_zero x.denom_ne_zero
    calc
      algebraMap ℂ[X] (RatFunc ℂ) x.denom * x - algebraMap ℂ[X] (RatFunc ℂ) x.num
          = algebraMap ℂ[X] (RatFunc ℂ) x.denom *
              (algebraMap ℂ[X] (RatFunc ℂ) x.num / algebraMap ℂ[X] (RatFunc ℂ) x.denom) -
              algebraMap ℂ[X] (RatFunc ℂ) x.num := by rw [RatFunc.num_div_denom]
      _ = 0 := by rw [mul_div_cancel₀ _ hd, sub_self]

private lemma trdeg_ratFunc_complex : Algebra.trdeg ℂ (RatFunc ℂ) = (1 : Cardinal) := by
  have _ : Algebra.IsAlgebraic ℂ[X] (RatFunc ℂ) := ratFunc_isAlgebraic_over_poly
  have h1 : Algebra.trdeg ℂ ℂ[X] + Algebra.trdeg ℂ[X] (RatFunc ℂ) =
      Algebra.trdeg ℂ (RatFunc ℂ) :=
    trdeg_add_eq ℂ ℂ[X] (A := RatFunc ℂ)
  rw [Polynomial.trdeg_of_isDomain, trdeg_eq_zero] at h1
  simpa using h1.symm

private noncomputable def F0 : FieldExt ℂ 1 where
  carrier := RatFunc ℂ
  trdeg_eq := trdeg_ratFunc_complex

private noncomputable def sqPolyAlgHom : ℂ[X] →ₐ[ℂ] ℂ[X] :=
  Polynomial.aeval (Polynomial.X ^ 2 : ℂ[X])

private lemma sqPolyAlgHom_apply (p : ℂ[X]) :
    sqPolyAlgHom p = p.comp (Polynomial.X ^ 2) := by
  change Polynomial.aeval (Polynomial.X ^ 2 : ℂ[X]) p = p.comp (Polynomial.X ^ 2)
  rw [Polynomial.comp_eq_aeval]

private lemma sqPoly_comp_ne_zero {p : ℂ[X]} (hp : p ≠ 0) :
    p.comp (Polynomial.X ^ 2) ≠ 0 := by
  intro h0
  have hlc : (p.comp (Polynomial.X ^ 2)).leadingCoeff = p.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by simp : (Polynomial.X ^ 2 : ℂ[X]).natDegree ≠ 0)]
    simp
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  exact hp (Polynomial.leadingCoeff_eq_zero.mp hlc.symm)

private lemma sqPoly_natDegree (p : ℂ[X]) :
    (p.comp (Polynomial.X ^ 2)).natDegree = p.natDegree * 2 := by
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]

private lemma sqPoly_even_odd_zero {p q : ℂ[X]}
    (h : p.comp (Polynomial.X ^ 2) + q.comp (Polynomial.X ^ 2) * Polynomial.X = 0) :
    p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq0
    have hqcomp : q.comp (Polynomial.X ^ 2) ≠ 0 := sqPoly_comp_ne_zero hq0
    have hp0 : p ≠ 0 := by
      intro hpz
      rw [hpz, Polynomial.zero_comp, zero_add] at h
      exact mul_ne_zero hqcomp Polynomial.X_ne_zero h
    have heq : p.comp (Polynomial.X ^ 2) = -(q.comp (Polynomial.X ^ 2) * Polynomial.X) :=
      eq_neg_of_add_eq_zero_left h
    have hdeg := congrArg Polynomial.natDegree heq
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_mul_X hqcomp,
      sqPoly_natDegree, sqPoly_natDegree] at hdeg
    omega
  refine ⟨?_, hq⟩
  rw [hq, Polynomial.zero_comp, zero_mul, add_zero] at h
  by_contra hp0
  exact sqPoly_comp_ne_zero hp0 h

private lemma exists_even_odd_poly (p : ℂ[X]) :
    ∃ p₀ p₁ : ℂ[X],
      p = p₀.comp (Polynomial.X ^ 2) + p₁.comp (Polynomial.X ^ 2) * Polynomial.X := by
  refine Polynomial.induction_on' p ?_ ?_
  · intro f g ⟨f₀, f₁, hf⟩ ⟨g₀, g₁, hg⟩
    refine ⟨f₀ + g₀, f₁ + g₁, ?_⟩
    rw [hf, hg, Polynomial.add_comp, Polynomial.add_comp]
    ring
  · intro n a
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨Polynomial.monomial k a, 0, ?_⟩
      rw [Polynomial.zero_comp, zero_mul, add_zero, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm 2 k]
    · refine ⟨0, Polynomial.monomial k a, ?_⟩
      rw [Polynomial.zero_comp, zero_add, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm 2 k, pow_succ, mul_assoc]

private lemma sqPoly_nonZeroDivisors :
    nonZeroDivisors ℂ[X] ≤
      Submonoid.comap
        (((IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)).comp sqPolyAlgHom) : ℂ[X] →+* RatFunc ℂ)
        (nonZeroDivisors (RatFunc ℂ)) := by
  intro p hp
  change algebraMap ℂ[X] (RatFunc ℂ) (sqPolyAlgHom p) ∈ nonZeroDivisors (RatFunc ℂ)
  rw [mem_nonZeroDivisors_iff_ne_zero, sqPolyAlgHom_apply]
  exact RatFunc.algebraMap_ne_zero
    (sqPoly_comp_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hp))

private noncomputable def psiAlgHom : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ :=
  RatFunc.liftAlgHom
    ((IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)).comp sqPolyAlgHom)
    sqPoly_nonZeroDivisors

private lemma psiAlgHom_algebraMap (p : ℂ[X]) :
    psiAlgHom (algebraMap ℂ[X] (RatFunc ℂ) p) =
      algebraMap ℂ[X] (RatFunc ℂ) (p.comp (Polynomial.X ^ 2)) := by
  unfold psiAlgHom
  have h := RatFunc.liftAlgHom_apply_div
    ((IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)).comp sqPolyAlgHom) sqPoly_nonZeroDivisors p 1
  simp only [map_one, div_one, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
    sqPolyAlgHom_apply] at h
  exact h

private lemma psiAlgHom_div (p q : ℂ[X]) :
    psiAlgHom (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
      algebraMap ℂ[X] (RatFunc ℂ) (p.comp (Polynomial.X ^ 2)) /
        algebraMap ℂ[X] (RatFunc ℂ) (q.comp (Polynomial.X ^ 2)) := by
  rw [map_div₀, psiAlgHom_algebraMap, psiAlgHom_algebraMap]

private noncomputable def psiTgtRingHom : F0.carrier →+* TgtCarrier F0 where
  toFun := psiAlgHom
  map_one' := psiAlgHom.map_one
  map_mul' := psiAlgHom.map_mul
  map_zero' := psiAlgHom.map_zero
  map_add' := psiAlgHom.map_add

private noncomputable def psiBasis :
    letI : Algebra F0.carrier (TgtCarrier F0) := psiTgtRingHom.toAlgebra
    Module.Basis (Fin 2) F0.carrier (TgtCarrier F0) := by
  letI : Algebra F0.carrier (TgtCarrier F0) := psiTgtRingHom.toAlgebra
  let v : Fin 2 → TgtCarrier F0 := ![(1 : RatFunc ℂ), RatFunc.X]
  have hli : LinearIndependent F0.carrier v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : psiAlgHom (g 0) + psiAlgHom (g 1) * RatFunc.X = 0 := by
      have h0 : g 0 • v 0 + g 1 • v 1 = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have h1 : psiAlgHom (g 0) * (1 : RatFunc ℂ) + psiAlgHom (g 1) * RatFunc.X = 0 := h0
      simpa using h1
    set a : RatFunc ℂ := g 0
    set b : RatFunc ℂ := g 1
    have hclear :
        algebraMap ℂ[X] (RatFunc ℂ)
          ((a.num * b.denom).comp (Polynomial.X ^ 2) +
            (b.num * a.denom).comp (Polynomial.X ^ 2) * Polynomial.X) = 0 := by
      have ha : algebraMap ℂ[X] (RatFunc ℂ) a.num / algebraMap ℂ[X] (RatFunc ℂ) a.denom = a :=
        RatFunc.num_div_denom a
      have hb : algebraMap ℂ[X] (RatFunc ℂ) b.num / algebraMap ℂ[X] (RatFunc ℂ) b.denom = b :=
        RatFunc.num_div_denom b
      have hda : algebraMap ℂ[X] (RatFunc ℂ) (a.denom.comp (Polynomial.X ^ 2)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (sqPoly_comp_ne_zero a.denom_ne_zero)
      have hdb : algebraMap ℂ[X] (RatFunc ℂ) (b.denom.comp (Polynomial.X ^ 2)) ≠ 0 :=
        RatFunc.algebraMap_ne_zero (sqPoly_comp_ne_zero b.denom_ne_zero)
      rw [← ha, ← hb, psiAlgHom_div, psiAlgHom_div] at hsum
      have hmul :
          (algebraMap ℂ[X] (RatFunc ℂ) (a.num.comp (Polynomial.X ^ 2)) /
              algebraMap ℂ[X] (RatFunc ℂ) (a.denom.comp (Polynomial.X ^ 2)) +
            algebraMap ℂ[X] (RatFunc ℂ) (b.num.comp (Polynomial.X ^ 2)) /
              algebraMap ℂ[X] (RatFunc ℂ) (b.denom.comp (Polynomial.X ^ 2)) * RatFunc.X) *
            (algebraMap ℂ[X] (RatFunc ℂ) (a.denom.comp (Polynomial.X ^ 2)) *
              algebraMap ℂ[X] (RatFunc ℂ) (b.denom.comp (Polynomial.X ^ 2))) = 0 := by
        rw [hsum, zero_mul]
      rw [Polynomial.mul_comp, Polynomial.mul_comp, map_add, map_mul, map_mul, map_mul,
        RatFunc.algebraMap_X]
      have hcalc :
          algebraMap ℂ[X] (RatFunc ℂ) (a.num.comp (Polynomial.X ^ 2)) *
              algebraMap ℂ[X] (RatFunc ℂ) (b.denom.comp (Polynomial.X ^ 2)) +
            algebraMap ℂ[X] (RatFunc ℂ) (b.num.comp (Polynomial.X ^ 2)) *
              algebraMap ℂ[X] (RatFunc ℂ) (a.denom.comp (Polynomial.X ^ 2)) * RatFunc.X =
          (algebraMap ℂ[X] (RatFunc ℂ) (a.num.comp (Polynomial.X ^ 2)) /
              algebraMap ℂ[X] (RatFunc ℂ) (a.denom.comp (Polynomial.X ^ 2)) +
            algebraMap ℂ[X] (RatFunc ℂ) (b.num.comp (Polynomial.X ^ 2)) /
              algebraMap ℂ[X] (RatFunc ℂ) (b.denom.comp (Polynomial.X ^ 2)) * RatFunc.X) *
            (algebraMap ℂ[X] (RatFunc ℂ) (a.denom.comp (Polynomial.X ^ 2)) *
              algebraMap ℂ[X] (RatFunc ℂ) (b.denom.comp (Polynomial.X ^ 2))) := by
        field_simp [hda, hdb]
      rw [hcalc, hmul]
    have hpoly :
        (a.num * b.denom).comp (Polynomial.X ^ 2) +
          (b.num * a.denom).comp (Polynomial.X ^ 2) * Polynomial.X = 0 :=
      RatFunc.algebraMap_injective ℂ (by simpa using hclear)
    have ⟨hp1, hp2⟩ := sqPoly_even_odd_zero hpoly
    have hanum : a.num = 0 := (mul_eq_zero.mp hp1).resolve_right b.denom_ne_zero
    have hbnum : b.num = 0 := (mul_eq_zero.mp hp2).resolve_right a.denom_ne_zero
    have ha0 : a = 0 := by rw [← RatFunc.num_div_denom a, hanum, map_zero, zero_div]
    have hb0 : b = 0 := by rw [← RatFunc.num_div_denom b, hbnum, map_zero, zero_div]
    intro i
    fin_cases i
    · exact ha0
    · exact hb0
  have hspan : ⊤ ≤ Submodule.span F0.carrier (Set.range v) := by
    intro x _
    rw [Submodule.mem_span_range_iff_exists_fun]
    let xr : RatFunc ℂ := x
    obtain ⟨q₀, q₁, hq⟩ := exists_even_odd_poly xr.denom
    let qBar : ℂ[X] := q₀.comp (Polynomial.X ^ 2) - q₁.comp (Polynomial.X ^ 2) * Polynomial.X
    have hqBar_ne : qBar ≠ 0 := by
      intro h0
      have h0' :
          q₀.comp (Polynomial.X ^ 2) + (-q₁).comp (Polynomial.X ^ 2) * Polynomial.X = 0 := by
        simpa [qBar, Polynomial.neg_comp, sub_eq_add_neg] using h0
      have ⟨hq₀, hnq₁⟩ := sqPoly_even_odd_zero h0'
      have hq₁ : q₁ = 0 := neg_eq_zero.mp hnq₁
      rw [hq₀, hq₁, Polynomial.zero_comp, zero_mul, add_zero] at hq
      exact xr.denom_ne_zero hq
    let d : ℂ[X] := q₀ ^ 2 - q₁ ^ 2 * Polynomial.X
    have hd_comp : d.comp (Polynomial.X ^ 2) = xr.denom * qBar := by
      rw [hq]
      simp only [d, qBar, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
        Polynomial.X_comp]
      ring
    have hd_ne : d ≠ 0 := by
      intro hd0
      rw [hd0, Polynomial.zero_comp] at hd_comp
      exact mul_ne_zero xr.denom_ne_zero hqBar_ne hd_comp.symm
    obtain ⟨r₀, r₁, hr⟩ := exists_even_odd_poly (xr.num * qBar)
    let c₀ : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) r₀ / algebraMap ℂ[X] (RatFunc ℂ) d
    let c₁ : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) r₁ / algebraMap ℂ[X] (RatFunc ℂ) d
    refine ⟨![c₀, c₁], ?_⟩
    rw [Fin.sum_univ_two]
    have hrat : psiAlgHom c₀ * (1 : RatFunc ℂ) + psiAlgHom c₁ * RatFunc.X = xr := by
      rw [mul_one, psiAlgHom_div, psiAlgHom_div, hd_comp]
      have hqB : algebraMap ℂ[X] (RatFunc ℂ) qBar ≠ 0 := RatFunc.algebraMap_ne_zero hqBar_ne
      have hden : algebraMap ℂ[X] (RatFunc ℂ) xr.denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero xr.denom_ne_zero
      have hnum_eq :
          algebraMap ℂ[X] (RatFunc ℂ) (r₀.comp (Polynomial.X ^ 2)) +
            algebraMap ℂ[X] (RatFunc ℂ) (r₁.comp (Polynomial.X ^ 2)) * RatFunc.X =
          algebraMap ℂ[X] (RatFunc ℂ) xr.num * algebraMap ℂ[X] (RatFunc ℂ) qBar := by
        rw [← RatFunc.algebraMap_X, ← map_mul, ← map_add, ← hr, map_mul]
      conv_rhs => rw [← RatFunc.num_div_denom xr]
      rw [map_mul, div_mul_eq_mul_div, ← add_div, div_eq_div_iff (mul_ne_zero hden hqB) hden,
        hnum_eq]
      ring
    exact hrat
  exact Module.Basis.mk hli hspan

private lemma psiAlgHom_finite : psiAlgHom.Finite := by
  let _ : Algebra F0.carrier (TgtCarrier F0) := psiTgtRingHom.toAlgebra
  have hfin : Module.Finite F0.carrier (TgtCarrier F0) := Module.Finite.of_basis psiBasis
  exact finite_transfer psiTgtRingHom.toAlgebra.toModule
    psiAlgHom.toRingHom.toAlgebra.toModule hfin
    (Equiv.refl _) (fun _ _ => rfl) (fun _ _ => rfl)

private noncomputable def psiMor : F0 ⟶ F0 :=
  FieldExt.Hom.mk psiAlgHom psiAlgHom_finite

private lemma homDeg_psiMor : homDeg psiMor = 2 := by
  unfold homDeg
  let _ : Algebra F0.carrier (TgtCarrier F0) := psiTgtRingHom.toAlgebra
  change Module.finrank F0.carrier (TgtCarrier F0) = 2
  rw [Module.finrank_eq_card_basis psiBasis]
  simp

private lemma v2Deg_psiMor : v2Deg psiMor = 1 := by
  unfold v2Deg
  rw [homDeg_psiMor]
  simp [Nat.Prime.factorization_self Nat.prime_two]

/-! ### Part 3: The `ψ`-invariant leading-coefficient log functional on `ℚ ⊗_ℤ Additive ℂ(X)ˣ` -/

private noncomputable def lcVal (x : RatFunc ℂ) : ℂ :=
  x.num.leadingCoeff / x.denom.leadingCoeff

private lemma lcVal_div (p q : ℂ[X]) (hq : q ≠ 0) :
    lcVal (algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q) =
      p.leadingCoeff / q.leadingCoeff := by
  set x := algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) q
  have hmul : x.num * q = p * x.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hlc := congrArg Polynomial.leadingCoeff hmul
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul] at hlc
  have hd1 : x.denom.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr x.denom_ne_zero
  have hd2 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  unfold lcVal
  rw [div_eq_div_iff hd1 hd2]
  exact hlc

private lemma lcVal_ne_zero {x : RatFunc ℂ} (hx : x ≠ 0) : lcVal x ≠ 0 := by
  unfold lcVal
  exact div_ne_zero
    (Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.num_ne_zero hx))
    (Polynomial.leadingCoeff_ne_zero.mpr x.denom_ne_zero)

private lemma lcVal_one : lcVal 1 = 1 := by
  have h : (1 : RatFunc ℂ) = algebraMap ℂ[X] (RatFunc ℂ) 1 / algebraMap ℂ[X] (RatFunc ℂ) 1 := by
    simp
  rw [h, lcVal_div 1 1 one_ne_zero]
  simp

private lemma lcVal_mul (x y : RatFunc ℂ) : lcVal (x * y) = lcVal x * lcVal y := by
  have hxy : x * y =
      algebraMap ℂ[X] (RatFunc ℂ) (x.num * y.num) /
        algebraMap ℂ[X] (RatFunc ℂ) (x.denom * y.denom) := by
    rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
  rw [hxy, lcVal_div _ _ (mul_ne_zero x.denom_ne_zero y.denom_ne_zero),
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, ← div_mul_div_comm]
  rfl

private lemma lcVal_algebraMap_complex (a : ℂ) :
    lcVal (algebraMap ℂ (RatFunc ℂ) a) = a := by
  have h : algebraMap ℂ (RatFunc ℂ) a =
      algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C a) / algebraMap ℂ[X] (RatFunc ℂ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_C]
    rfl
  rw [h, lcVal_div _ _ one_ne_zero]
  simp

private lemma lcVal_psi (x : RatFunc ℂ) : lcVal (psiAlgHom x) = lcVal x := by
  conv_lhs => rw [← RatFunc.num_div_denom x]
  rw [psiAlgHom_div, lcVal_div _ _ (sqPoly_comp_ne_zero x.denom_ne_zero),
    Polynomial.leadingCoeff_comp (by simp : (Polynomial.X ^ 2 : ℂ[X]).natDegree ≠ 0),
    Polynomial.leadingCoeff_comp (by simp : (Polynomial.X ^ 2 : ℂ[X]).natDegree ≠ 0)]
  simp [lcVal]

private noncomputable def logLcAddHom : Additive F0.carrierˣ →+ ℝ where
  toFun u := Real.log ‖lcVal (Additive.toMul u : F0.carrierˣ).val‖
  map_zero' := by
    change Real.log ‖lcVal (1 : RatFunc ℂ)‖ = 0
    simp [lcVal_one]
  map_add' u v := by
    let xu : RatFunc ℂ := (Additive.toMul u : F0.carrierˣ).val
    let xv : RatFunc ℂ := (Additive.toMul v : F0.carrierˣ).val
    have hxu : xu ≠ 0 := Units.ne_zero (Additive.toMul u : F0.carrierˣ)
    have hxv : xv ≠ 0 := Units.ne_zero (Additive.toMul v : F0.carrierˣ)
    change Real.log ‖lcVal (xu * xv)‖ = Real.log ‖lcVal xu‖ + Real.log ‖lcVal xv‖
    rw [lcVal_mul, norm_mul, Real.log_mul]
    · exact norm_ne_zero_iff.mpr (lcVal_ne_zero hxu)
    · exact norm_ne_zero_iff.mpr (lcVal_ne_zero hxv)

private noncomputable def phiMap : ((multQFunctor ℂ 1).obj F0) →ₗ[ℤ] ℝ :=
  TensorProduct.lift
    { toFun := fun q =>
        { toFun := fun u => (q : ℝ) * logLcAddHom u
          map_add' := fun u v => by rw [map_add, mul_add]
          map_smul' := fun n u => by
            simp only [RingHom.id_apply, zsmul_eq_mul, map_zsmul]
            ring }
      map_add' := fun q₁ q₂ => by
        ext u
        simp [Rat.cast_add, add_mul]
      map_smul' := fun n q => by
        ext u
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast]
        ring }

private lemma phiMap_tmul (q : ℚ) (u : F0.carrierˣ) :
    phiMap (q ⊗ₜ[ℤ] Additive.ofMul u) = (q : ℝ) * Real.log ‖lcVal u.val‖ :=
  rfl

private lemma phiMap_psi (z : (multQFunctor ℂ 1).obj F0) :
    phiMap (((multQFunctor ℂ 1).map psiMor) z) = phiMap z := by
  refine TensorProduct.induction_on (M := ℚ) (N := Additive F0.carrierˣ) z ?_ ?_ ?_
  · change phiMap (((multQFunctor ℂ 1).map psiMor).hom (0 : (multQFunctor ℂ 1).obj F0)) =
      phiMap (0 : (multQFunctor ℂ 1).obj F0)
    rw [map_zero, map_zero]
  · intro q u
    rcases Additive.ofMul.surjective u with ⟨u, rfl⟩
    rw [multQ_map_tmul, phiMap_tmul, phiMap_tmul]
    let xu : RatFunc ℂ := u.val
    change (q : ℝ) * Real.log ‖lcVal (psiAlgHom xu)‖ = (q : ℝ) * Real.log ‖lcVal xu‖
    rw [lcVal_psi]
  · intro x y hx hy
    let x' : (multQFunctor ℂ 1).obj F0 := x
    let y' : (multQFunctor ℂ 1).obj F0 := y
    change phiMap (((multQFunctor ℂ 1).map psiMor).hom (x' + y')) = phiMap (x' + y')
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hx hy

private lemma phiMap_cocycle_psi : phiMap (cocycle psiMor) = Real.log 2 := by
  unfold cocycle
  rw [v2Deg_psiMor, phiMap_tmul, Rat.cast_one, one_mul]
  change Real.log ‖lcVal (algebraMap ℂ (RatFunc ℂ) 2)‖ = Real.log 2
  rw [lcVal_algebraMap_complex]
  norm_num

/-! ### Part 4: Disproof of `OMA.S_mo_466134.main` -/

private theorem not_main : ¬ (type_of% @OMA.S_mo_466134.main) := by
  intro hmain
  let _ : CategoryTheory.HasExt (FieldExt ℂ 1 ⥤ ModuleCat.{0} ℚ) :=
    CategoryTheory.HasExt.standard (FieldExt ℂ 1 ⥤ ModuleCat.{0} ℚ)
  have hsub : Subsingleton (CategoryTheory.Abelian.Ext
      ((Functor.const (FieldExt ℂ 1)).obj (ModuleCat.of ℚ ℚ))
      (multQFunctor ℂ 1) 1) :=
    hmain ℂ 1 1 le_rfl
  have hS : extShortComplex.ShortExact := extShortComplex_shortExact
  have hzero :
      (CategoryTheory.Abelian.Ext.mk₀ (𝟙 extShortComplex.X₃)).comp
        hS.extClass (zero_add 1) = 0 :=
    @Subsingleton.elim _ hsub _ _
  obtain ⟨x₂, hx₂⟩ := CategoryTheory.Abelian.Ext.covariant_sequence_exact₃
    extShortComplex.X₃ hS (CategoryTheory.Abelian.Ext.mk₀ (𝟙 extShortComplex.X₃))
    (zero_add 1) hzero
  let s : extShortComplex.X₃ ⟶ extShortComplex.X₂ :=
    CategoryTheory.Abelian.Ext.homEquiv₀ x₂
  have hs_split : s ≫ extShortComplex.g = 𝟙 extShortComplex.X₃ := by
    apply (CategoryTheory.Abelian.Ext.mk₀_bijective extShortComplex.X₃ extShortComplex.X₃).1
    rw [← CategoryTheory.Abelian.Ext.mk₀_comp_mk₀,
      CategoryTheory.Abelian.Ext.mk₀_homEquiv₀_apply]
    exact hx₂
  let p0 : ((multQFunctor ℂ 1).obj F0) × ℚ := (s.app F0) (1 : ℚ)
  have hp0_snd : p0.2 = 1 := by
    have h := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => f (1 : ℚ))
      (congrArg (fun η : extShortComplex.X₃ ⟶ extShortComplex.X₃ => η.app F0) hs_split)
    change ((s.app F0) (1 : ℚ)).2 = 1 at h
    exact h
  have hnat := congrArg (fun f : ModuleCat.of ℚ ℚ ⟶ extFunctor.obj F0 => (f (1 : ℚ)).1)
    (s.naturality psiMor)
  change p0.1 = ((multQFunctor ℂ 1).map psiMor).hom p0.1 + p0.2 • cocycle psiMor at hnat
  rw [hp0_snd, one_smul] at hnat
  have hphi := congrArg phiMap hnat
  rw [map_add, phiMap_psi, phiMap_cocycle_psi] at hphi
  have hlog0 : Real.log 2 = 0 := by linarith
  have hlog_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end OMA.MO466134Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_466134.main) :=
  OMA.MO466134Proof.not_main
