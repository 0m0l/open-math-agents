import OMAStatements.S_mo_294146
import Mathlib

open scoped ContDiff Manifold TensorProduct Topology
open Algebra.TensorProduct Ideal

namespace OMA.P_mo_294146

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b62fa1759b562513d5cfb063300b20a8496a2be5/proofs/mo-300429.lean#L256-L268 (via LTS Wiki)
lemma extend_alg {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    (F : IntermediateField K E) [Algebra.IsAlgebraic F E] (d : Derivation K F E) :
    ∃ D : Derivation K E E, ∀ x : F, D x = d x := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  haveI : Algebra.IsSeparable F E := inferInstance
  haveI : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale K F E
  let f : Ω[F⁄K] →ₗ[F] E := d.liftKaehlerDifferential
  let g : Ω[E⁄K] →ₗ[E] E := hbc.lift f
  refine ⟨g.compDer (KaehlerDifferential.D K E), fun x => ?_⟩
  show g (KaehlerDifferential.D K E (algebraMap F E x)) = d x
  rw [← KaehlerDifferential.map_D K K F E x, IsBaseChange.lift_eq]
  exact d.liftKaehlerDifferential_comp_D x

lemma exists_derivation_of_algebraicIndependent {K E ι : Type*} [Field K] [CharZero K]
    [Field E] [Algebra K E] (t : ι → E) (ht : AlgebraicIndependent K t)
    [DecidableEq ι] (i : ι) :
    ∃ D : Derivation K E E, ∀ j : ι, D (t j) = if j = i then 1 else 0 := by
  classical
  have hinj : Function.Injective t := ht.injective
  have hset : AlgebraicIndepOn K id (Set.range t) := by
    rw [AlgebraicIndepOn]
    let e := Equiv.ofInjective t hinj
    have hcomp : (fun x : Set.range t => id (x : E)) = t ∘ e.symm := by
      ext x
      have hx : t (e.symm x) = (x : E) := by
        simpa [e] using Equiv.apply_ofInjective_symm hinj x
      exact hx.symm
    rw [hcomp, algebraicIndependent_iff_injective_aeval]
    intro p₁ p₂ hp
    have hinj_t := algebraicIndependent_iff_injective_aeval.mp ht
    let p₁' := MvPolynomial.rename e.symm p₁
    let p₂' := MvPolynomial.rename e.symm p₂
    have hp' : MvPolynomial.aeval t p₁' = MvPolynomial.aeval t p₂' := by
      simpa [p₁', p₂', MvPolynomial.aeval_rename] using hp
    have hp0 : p₁' = p₂' := hinj_t hp'
    exact (MvPolynomial.rename_injective e.symm e.symm.injective) hp0
  obtain ⟨B, hsub, hB⟩ := exists_isTranscendenceBasis_superset (R := K) hset
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : B → E))) E :=
    hB.isAlgebraic_field
  let bi : B := ⟨t i, hsub ⟨i, rfl⟩⟩
  let A := MvPolynomial B K
  let FR := FractionRing A
  let φ0 : K →+* TrivSqZeroExt FR FR :=
    (TrivSqZeroExt.inlHom FR FR).comp (algebraMap K FR)
  let ψ : A →+* TrivSqZeroExt FR FR :=
    MvPolynomial.eval₂Hom φ0 (fun b : B =>
      TrivSqZeroExt.inl (algebraMap A FR (MvPolynomial.X b)) +
        TrivSqZeroExt.inr (if b = bi then 1 else 0))
  have hψfst : ∀ p : A, (ψ p).fst = algebraMap A FR p := by
    intro p
    have hext : (TrivSqZeroExt.fstHom FR FR FR).toRingHom.comp ψ = algebraMap A FR := by
      apply MvPolynomial.ringHom_ext
      · intro c
        dsimp only [ψ]
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
        simp only [φ0, RingHom.comp_apply, TrivSqZeroExt.fstHom_apply, TrivSqZeroExt.fst_inl,
          IsScalarTower.algebraMap_apply K A FR]
        rfl
      · intro b
        simp [ψ]
    exact RingHom.congr_fun hext p
  have hunit : ∀ y : nonZeroDivisors A, IsUnit (ψ y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hψfst]
    exact IsFractionRing.isUnit_map_of_injective (IsFractionRing.injective A FR) y
  let Φ : FR →+* TrivSqZeroExt FR FR := IsLocalization.lift hunit
  have hΦfst : ∀ x : FR, (Φ x).fst = x := by
    have hext : (TrivSqZeroExt.fstHom FR FR FR).toRingHom.comp Φ = RingHom.id FR := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors A)
      apply RingHom.ext
      intro p
      change (Φ (algebraMap A FR p)).fst = algebraMap A FR p
      dsimp only [Φ]
      rw [IsLocalization.lift_eq, hψfst]
    exact RingHom.congr_fun hext
  let F := IntermediateField.adjoin K (Set.range ((↑) : B → E))
  let e : FR ≃ₐ[K] F := hB.1.aevalEquivField
  have hΦK : ∀ c : K, Φ (algebraMap K FR c) = TrivSqZeroExt.inl (algebraMap K FR c) := by
    intro c
    have hc : algebraMap K FR c = algebraMap A FR (MvPolynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply K A FR]
      rfl
    rw [hc]
    dsimp only [Φ, ψ]
    rw [IsLocalization.lift_eq, MvPolynomial.eval₂Hom_C]
    rfl
  let dFR : Derivation K FR FR :=
    { toFun := fun x => (Φ x).snd
      map_add' := fun x y => congrArg TrivSqZeroExt.snd (map_add Φ x y)
      map_smul' := fun c x => by
        change (Φ (c • x)).snd = c • (Φ x).snd
        rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hΦK, hΦfst]
        simp [Algebra.smul_def]
      map_one_eq_zero' := congrArg TrivSqZeroExt.snd (map_one Φ)
      leibniz' := fun x y => by
        change (Φ (x * y)).snd = x • (Φ y).snd + y • (Φ x).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hΦfst, hΦfst]
        simp only [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
        ring }
  let d : Derivation K F E :=
    { toFun := fun z => algebraMap F E (e (dFR (e.symm z)))
      map_add' := fun x y => by
        change algebraMap F E (e (dFR (e.symm (x + y)))) =
          algebraMap F E (e (dFR (e.symm x))) + algebraMap F E (e (dFR (e.symm y)))
        rw [map_add, map_add, map_add, map_add]
      map_smul' := fun c z => by
        change algebraMap F E (e (dFR (e.symm (c • z)))) =
          c • algebraMap F E (e (dFR (e.symm z)))
        have h1 : e.symm (c • z) = algebraMap K FR c * e.symm z := by
          rw [Algebra.smul_def, map_mul, AlgEquiv.commutes]
        rw [h1, dFR.leibniz, dFR.map_algebraMap, smul_zero, add_zero, smul_eq_mul,
          map_mul, AlgEquiv.commutes, map_mul, IntermediateField.algebraMap_apply,
          IntermediateField.algebraMap_apply, Algebra.smul_def]
        rfl
      map_one_eq_zero' := by
        change algebraMap F E (e (dFR (e.symm 1))) = 0
        simp
      leibniz' := fun x y => by
        change algebraMap F E (e (dFR (e.symm (x * y)))) =
          x • algebraMap F E (e (dFR (e.symm y))) + y • algebraMap F E (e (dFR (e.symm x)))
        rw [map_mul, dFR.leibniz, map_add, map_add]
        simp only [smul_eq_mul, map_mul, Algebra.smul_def, IntermediateField.algebraMap_apply,
          AlgEquiv.apply_symm_apply, MulMemClass.coe_mul] }
  obtain ⟨D, hD⟩ := extend_alg F d
  refine ⟨D, fun j => ?_⟩
  let bj : B := ⟨t j, hsub ⟨j, rfl⟩⟩
  have hmem : t j ∈ F := IntermediateField.subset_adjoin K _ ⟨bj, rfl⟩
  have heq : D (t j) = d ⟨t j, hmem⟩ := hD ⟨t j, hmem⟩
  rw [heq]
  have he_bj : e.symm ⟨t j, hmem⟩ = algebraMap A FR (MvPolynomial.X bj) := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [hB.1.aevalEquivField_algebraMap_apply_coe]
    simp [bj]
  change (e (dFR (e.symm ⟨t j, hmem⟩)) : E) = if j = i then 1 else 0
  rw [he_bj]
  have hdFR : dFR (algebraMap A FR (MvPolynomial.X bj)) = if bj = bi then 1 else 0 := by
    change (Φ (algebraMap A FR (MvPolynomial.X bj))).snd = _
    dsimp only [Φ, ψ]
    rw [IsLocalization.lift_eq, MvPolynomial.eval₂Hom_X']
    simp
  rw [hdFR]
  by_cases hji : j = i
  · subst hji
    simp [bj, bi]
  · have hne : bj ≠ bi := fun h => hji (hinj (congrArg Subtype.val h))
    simp [hne, hji]

noncomputable def circleFun (a : ℝ) : C^∞⟮(𝓡 1), Circle; ℝ⟯ :=
  ⟨fun z : Circle => Real.exp (a * (z : ℂ).im), by
    haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
    let c : Circle → ℂ := (↑)
    have h1 : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω c := contMDiff_coe_sphere
    have h2 : ContDiff ℝ ∞ (fun w : ℂ => Real.exp (a * w.im)) :=
      Real.contDiff_exp.comp (contDiff_const.mul Complex.imCLM.contDiff)
    exact h2.contMDiff.comp (h1.of_le le_top)⟩

noncomputable def toRealFun (f : C^∞⟮(𝓡 1), Circle; ℝ⟯) : ℝ → ℝ :=
  fun t => f (Circle.exp t)

lemma contDiff_toRealFun (f : C^∞⟮(𝓡 1), Circle; ℝ⟯) : ContDiff ℝ ∞ (toRealFun f) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := contMDiff_circleExp
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (toRealFun f) := f.contMDiff.comp h1
  exact contMDiff_iff_contDiff.mp h2

noncomputable def taylorPS : C^∞⟮(𝓡 1), Circle; ℝ⟯ →ₐ[ℝ] PowerSeries ℝ where
  toFun f := PowerSeries.mk (fun n => iteratedDeriv n (toRealFun f) 0 / (n.factorial : ℝ))
  map_one' := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    have h1 : toRealFun 1 = fun _ => (1 : ℝ) := rfl
    rw [h1]
    cases n with
    | zero => simp [iteratedDeriv_zero]
    | succ k => simp [iteratedDeriv_const]
  map_mul' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hmul : toRealFun (f * g) = toRealFun f * toRealFun g := rfl
    have hf : ContDiffAt ℝ n (toRealFun f) 0 :=
      (contDiff_toRealFun f).contDiffAt.of_le (mod_cast le_top)
    have hg : ContDiffAt ℝ n (toRealFun g) 0 :=
      (contDiff_toRealFun g).contDiffAt.of_le (mod_cast le_top)
    rw [hmul, iteratedDeriv_mul hf hg, Finset.sum_div]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (iteratedDeriv i (toRealFun f) 0 / (i.factorial : ℝ)) *
        (iteratedDeriv j (toRealFun g) 0 / (j.factorial : ℝ))) n]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hfac : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hnkf : ((n - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hkf, hnkf, hnf]
    rw [← hfac]
    ring
  map_zero' := by
    ext n
    simp only [PowerSeries.coeff_mk, map_zero]
    have h0 : toRealFun 0 = fun _ => (0 : ℝ) := rfl
    rw [h0, iteratedDeriv_const]
    simp
  map_add' f g := by
    ext n
    simp only [PowerSeries.coeff_mk, map_add]
    have hadd : toRealFun (f + g) = toRealFun f + toRealFun g := rfl
    have hf : ContDiffAt ℝ n (toRealFun f) 0 :=
      (contDiff_toRealFun f).contDiffAt.of_le (mod_cast le_top)
    have hg : ContDiffAt ℝ n (toRealFun g) 0 :=
      (contDiff_toRealFun g).contDiffAt.of_le (mod_cast le_top)
    rw [hadd, iteratedDeriv_add hf hg]
    simp [add_div]
  commutes' r := by
    ext n
    simp only [PowerSeries.coeff_mk, Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_smul]
    have hr : toRealFun (r • 1) = fun _ => r := funext fun _ => by simp [toRealFun]
    rw [hr]
    cases n with
    | zero => simp [iteratedDeriv_zero]
    | succ k => simp [iteratedDeriv_const]

lemma log_primes_linear_independent (n : ℕ) (f : Fin n → ℕ) (hf : ∀ i, (f i).Prime)
    (hinj : Function.Injective f) (α β : Fin n → ℕ)
    (hsum : ∑ i, (α i : ℝ) * Real.log (f i : ℝ) = ∑ i, (β i : ℝ) * Real.log (f i : ℝ)) :
    α = β := by
  have hlog : Real.log (∏ i, ((f i : ℝ) ^ α i)) = Real.log (∏ i, ((f i : ℝ) ^ β i)) := by
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hf i).ne_zero)),
      Real.log_prod (fun i _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hf i).ne_zero))]
    simp only [Real.log_pow]
    exact hsum
  have hpos1 : (0 : ℝ) < ∏ i, ((f i : ℝ) ^ α i) :=
    Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hf i).pos) _
  have hpos2 : (0 : ℝ) < ∏ i, ((f i : ℝ) ^ β i) :=
    Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hf i).pos) _
  have hreal : (∏ i, ((f i : ℝ) ^ α i)) = ∏ i, ((f i : ℝ) ^ β i) :=
    Real.log_injOn_pos hpos1 hpos2 hlog
  have hnat : ∏ i, f i ^ α i = ∏ i, f i ^ β i := by
    exact_mod_cast hreal
  ext i
  have hpadic := congrArg (padicValNat (f i)) hnat
  haveI : Fact (f i).Prime := ⟨hf i⟩
  have hprod_val : ∀ (s : Finset (Fin n)) (γ : Fin n → ℕ),
      padicValNat (f i) (∏ j ∈ s, f j ^ γ j) = ∑ j ∈ s, padicValNat (f i) (f j ^ γ j) := by
    intro s γ
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      rw [padicValNat.mul (pow_ne_zero _ (hf a).ne_zero)
        (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hf j).ne_zero), ih]
  rw [hprod_val Finset.univ α, hprod_val Finset.univ β] at hpadic
  have hpow_val : ∀ (j : Fin n) (k : ℕ),
      padicValNat (f i) (f j ^ k) = if j = i then k else 0 := by
    intro j k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, padicValNat.mul (pow_ne_zero _ (hf j).ne_zero) (hf j).ne_zero, ih]
      by_cases hji : j = i
      · subst hji
        simp [padicValNat.self (hf j).one_lt]
      · have hndvd : ¬ (f i ∣ f j) := fun hdvd =>
          hji (hinj ((Nat.prime_dvd_prime_iff_eq (hf i) (hf j)).mp hdvd).symm)
        simp [hji, padicValNat.eq_zero_of_not_dvd hndvd]
  have hterm : ∀ (γ : Fin n → ℕ), ∑ j, padicValNat (f i) (f j ^ γ j) = γ i := by
    intro γ
    simp_rw [hpow_val]
    simp
  rw [hterm α, hterm β] at hpadic
  exact hpadic

lemma algebraicIndependent_circleFuns (n : ℕ) :
    let p : Fin n → ℕ := fun i => Nat.nth Nat.Prime i
    let F := FractionRing (PowerSeries ℝ)
    let π : C^∞⟮(𝓡 1), Circle; ℝ⟯ →ₐ[ℝ] F :=
      (IsScalarTower.toAlgHom ℝ (PowerSeries ℝ) F).comp taylorPS
    AlgebraicIndependent ℝ (fun i : Fin n => π (circleFun (Real.log (p i : ℝ)))) := by
  intro p F π
  have hp_prime : ∀ i, (p i).Prime := fun i => Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hp_inj : Function.Injective p := fun i j hij => by
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hij
    exact Fin.ext this
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro Q hQ
  have hQ0 : MvPolynomial.aeval (fun i => taylorPS (circleFun (Real.log (p i : ℝ)))) Q = 0 := by
    have hinjF : Function.Injective (algebraMap (PowerSeries ℝ) F) :=
      IsFractionRing.injective (PowerSeries ℝ) F
    apply hinjF
    rw [map_zero]
    have hcomm : (algebraMap (PowerSeries ℝ) F)
        (MvPolynomial.aeval (fun i => taylorPS (circleFun (Real.log (p i : ℝ)))) Q) =
        MvPolynomial.aeval (fun i => π (circleFun (Real.log (p i : ℝ)))) Q := by
      have : (IsScalarTower.toAlgHom ℝ (PowerSeries ℝ) F).comp
          (MvPolynomial.aeval (fun i => taylorPS (circleFun (Real.log (p i : ℝ))))) =
          MvPolynomial.aeval (fun i => π (circleFun (Real.log (p i : ℝ)))) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [π]
      exact AlgHom.congr_fun this Q
    rw [hcomm, hQ]
  let f : C^∞⟮(𝓡 1), Circle; ℝ⟯ :=
    MvPolynomial.aeval (fun i => circleFun (Real.log (p i : ℝ))) Q
  have hf_eq : taylorPS f = MvPolynomial.aeval
      (fun i => taylorPS (circleFun (Real.log (p i : ℝ)))) Q := by
    have : taylorPS.comp (MvPolynomial.aeval (fun i => circleFun (Real.log (p i : ℝ)))) =
        MvPolynomial.aeval (fun i => taylorPS (circleFun (Real.log (p i : ℝ)))) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp
    exact AlgHom.congr_fun this Q
  rw [← hf_eq] at hQ0
  have hderiv0 : ∀ m : ℕ, iteratedDeriv m (toRealFun f) 0 = 0 := by
    intro m
    have := congrArg (fun s : PowerSeries ℝ => PowerSeries.coeff m s) hQ0
    simp only [taylorPS, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, map_zero] at this
    exact (div_eq_zero_iff.mp this).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  let lam (α : Fin n →₀ ℕ) : ℝ := ∑ i, (α i : ℝ) * Real.log (p i : ℝ)
  let h (u : ℝ) : ℝ := ∑ α ∈ Q.support, Q.coeff α * Real.exp (lam α * u)
  let toRealHom : C^∞⟮(𝓡 1), Circle; ℝ⟯ →ₐ[ℝ] (ℝ → ℝ) :=
    { toFun := toRealFun
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have htoReal : ∀ t : ℝ, toRealFun f t = h (Real.sin t) := by
    intro t
    have h1 : toRealFun f = MvPolynomial.aeval (fun i => toRealFun (circleFun (Real.log (p i : ℝ)))) Q := by
      have : toRealHom.comp (MvPolynomial.aeval (fun i => circleFun (Real.log (p i : ℝ)))) =
          MvPolynomial.aeval (fun i => toRealHom (circleFun (Real.log (p i : ℝ)))) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp
      exact AlgHom.congr_fun this Q
    rw [h1]
    have h2 : ∀ g : Fin n → ℝ → ℝ, MvPolynomial.aeval g Q t =
        ∑ α ∈ Q.support, Q.coeff α * ∏ i : Fin n, g i t ^ α i := by
      intro g
      conv_lhs => rw [MvPolynomial.as_sum Q]
      simp only [map_sum, map_smul, MvPolynomial.aeval_monomial, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Finsupp.prod, Finset.prod_apply, Pi.pow_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      rw [← Finset.prod_subset (Finset.subset_univ α.support)]
      intro i _ hi
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [h2]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    have hsin : ∀ i : Fin n, toRealFun (circleFun (Real.log (p i : ℝ))) t =
        Real.exp (Real.log (p i : ℝ) * Real.sin t) := by
      intro i
      simp [toRealFun, circleFun, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    simp_rw [hsin, ← Real.exp_nat_mul]
    rw [← Real.exp_sum]
    congr 1
    simp only [lam, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hAnal : AnalyticAt ℝ (fun t => h (Real.sin t)) 0 := by
    change AnalyticAt ℝ (fun t => ∑ α ∈ Q.support, Q.coeff α * Real.exp (lam α * Real.sin t)) 0
    refine Finset.analyticAt_fun_sum Q.support fun α _ => ?_
    exact analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul Real.analyticAt_sin))
  have horder : analyticOrderAt (fun t => h (Real.sin t)) 0 = ⊤ := by
    by_contra hne
    cases ho : analyticOrderAt (fun t => h (Real.sin t)) 0 with
    | top => exact hne ho
    | coe k =>
      have hk : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun t => h (Real.sin t)) 0 := by
        rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hAnal]
        intro i _
        have hfun : (fun t => h (Real.sin t)) = toRealFun f := funext (fun t => (htoReal t).symm)
        rw [hfun]
        exact hderiv0 i
      rw [ho] at hk
      exact absurd (Nat.cast_le.mp hk) (by omega)
  have hev_sin : ∀ᶠ t in 𝓝 (0 : ℝ), h (Real.sin t) = 0 :=
    analyticOrderAt_eq_top.mp horder
  have hev_u : ∀ᶠ u in 𝓝 (0 : ℝ), h u = 0 := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), h (Real.sin (Real.arcsin u)) = 0 :=
      (Real.continuous_arcsin.continuousAt.tendsto).eventually (by
        rw [Real.arcsin_zero]
        exact hev_sin)
    have h2 : ∀ᶠ u in 𝓝 (0 : ℝ), u ∈ Set.Icc (-1 : ℝ) 1 :=
      Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [h1, h2] with u hu1 hu2
    rwa [Real.sin_arcsin hu2.1 hu2.2] at hu1
  have hderiv_h : ∀ m : ℕ, iteratedDeriv m h 0 = 0 := by
    intro m
    have hev_eq : h =ᶠ[𝓝 (0 : ℝ)] fun _ : ℝ => (0 : ℝ) := hev_u
    have h0 : iteratedDeriv m h 0 = iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) 0 :=
      Filter.EventuallyEq.iteratedDeriv_eq m hev_eq
    simpa [iteratedDeriv_const] using h0
  have hexp_deriv : ∀ (c : ℝ) (m : ℕ) (u : ℝ),
      iteratedDeriv m (fun x => Real.exp (c * x)) u = c ^ m * Real.exp (c * u) := by
    intro c m
    induction m with
    | zero => intro u; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro u
      rw [iteratedDeriv_succ]
      have hf : (iteratedDeriv m (fun y => Real.exp (c * y))) =
          (fun x => c ^ m * Real.exp (c * x)) := funext ih
      rw [hf]
      have hd : HasDerivAt (fun x => c ^ m * Real.exp (c * x))
          (c ^ m * (Real.exp (c * u) * c)) u := by
        simpa using (Real.hasDerivAt_exp (c * u)).comp u ((hasDerivAt_id u).const_mul c) |>.const_mul (c ^ m)
      rw [hd.deriv]
      ring
  have hsum_pow : ∀ m : ℕ, ∑ α ∈ Q.support, Q.coeff α * (lam α) ^ m = 0 := by
    intro m
    have hm := hderiv_h m
    have hdiff : ∀ α ∈ Q.support, ContDiffAt ℝ m (fun u => Q.coeff α * Real.exp (lam α * u)) 0 := by
      intro α _
      exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt.of_le
        (mod_cast le_top)
    have hlin : iteratedDeriv m h 0 =
        ∑ α ∈ Q.support, Q.coeff α * iteratedDeriv m (fun u => Real.exp (lam α * u)) 0 := by
      have hsum_ind : ∀ (s : Finset (Fin n →₀ ℕ)),
          iteratedDeriv m (fun u => ∑ α ∈ s, Q.coeff α * Real.exp (lam α * u)) 0 =
          ∑ α ∈ s, Q.coeff α * iteratedDeriv m (fun u => Real.exp (lam α * u)) 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [iteratedDeriv_const]
        | insert a s ha ih =>
          have h1 : (fun u => ∑ α ∈ insert a s, Q.coeff α * Real.exp (lam α * u)) =
              (fun u => Q.coeff a * Real.exp (lam a * u)) +
                (fun u => ∑ α ∈ s, Q.coeff α * Real.exp (lam α * u)) := by
            ext u; simp [Finset.sum_insert ha]
          have ha_diff : ContDiffAt ℝ m (fun u => Q.coeff a * Real.exp (lam a * u)) 0 :=
            (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt.of_le
              (mod_cast le_top)
          have hs_diff : ContDiffAt ℝ m (fun u => ∑ α ∈ s, Q.coeff α * Real.exp (lam α * u)) 0 := by
            refine ContDiffAt.sum fun β _ => ?_
            exact (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt.of_le
              (mod_cast le_top)
          rw [h1, iteratedDeriv_add ha_diff hs_diff, Finset.sum_insert ha, ih]
          congr 1
          have hcomm : (fun u => Q.coeff a * Real.exp (lam a * u)) =
              (fun u => Real.exp (lam a * u) * Q.coeff a) := by ext u; ring
          rw [hcomm, iteratedDeriv_mul_const_field, mul_comm]
      exact hsum_ind Q.support
    rw [hlin] at hm
    simpa [hexp_deriv] using hm
  have hpoly : ∀ R : Polynomial ℝ, ∑ α ∈ Q.support, Q.coeff α * R.eval (lam α) = 0 := by
    intro R
    induction R using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
    | monomial m a =>
      simp only [Polynomial.eval_monomial]
      calc ∑ α ∈ Q.support, Q.coeff α * (a * lam α ^ m)
          = a * ∑ α ∈ Q.support, Q.coeff α * lam α ^ m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => by ring
        _ = a * 0 := by rw [hsum_pow m]
        _ = 0 := mul_zero a
  ext α
  rw [MvPolynomial.coeff_zero]
  by_cases hα : α ∈ Q.support
  · let R : Polynomial ℝ := ∏ β ∈ Q.support.erase α, (Polynomial.X - Polynomial.C (lam β))
    have hR := hpoly R
    rw [Finset.sum_eq_single α] at hR
    · have hne0 : R.eval (lam α) ≠ 0 := by
        simp only [R, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        rw [Finset.prod_ne_zero_iff]
        intro β hβ
        rw [Finset.mem_erase] at hβ
        intro hsub
        have hlam : lam α = lam β := sub_eq_zero.mp hsub
        have heq : (α : Fin n → ℕ) = β := log_primes_linear_independent n p hp_prime hp_inj α β hlam
        exact hβ.1 (DFunLike.ext' heq).symm
      exact (mul_eq_zero.mp hR).resolve_right hne0
    · intro β hβ hβα
      have hmem : β ∈ Q.support.erase α := Finset.mem_erase.mpr ⟨hβα, hβ⟩
      have h0 : R.eval (lam β) = 0 := by
        simp only [R, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero hmem (sub_self _)
      rw [h0, mul_zero]
    · intro hnot; exact absurd hα hnot
  · exact MvPolynomial.notMem_support_iff.mp hα

lemma not_lodaySmooth_of_derivation {A F : Type} [CommRing A] [Algebra ℝ A] [Field F] [Algebra ℝ F]
    (m : Ideal A) [m.IsMaximal] (π : A →ₐ[ℝ] F)
    (hπ_unit : ∀ s : m.primeCompl, IsUnit (π s))
    (rs : List (Localization (Ideal.comap (Algebra.TensorProduct.lmul' ℝ (S := A)).toRingHom m).primeCompl))
    (hrs : Ideal.ofList rs = RingHom.ker
      (IsLocalization.map (Localization m.primeCompl)
        (Algebra.TensorProduct.lmul' ℝ (S := A)).toRingHom
        (show (Ideal.comap (Algebra.TensorProduct.lmul' ℝ (S := A)).toRingHom m).primeCompl ≤
            Submonoid.comap (Algebra.TensorProduct.lmul' ℝ (S := A)).toRingHom m.primeCompl from
          fun x hx => by
            rw [Submonoid.mem_comap, Ideal.mem_primeCompl_iff]
            rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap] at hx
            exact hx)))
    (f : Fin (rs.length + 1) → A)
    (DF : Fin (rs.length + 1) → Derivation ℝ F F)
    (hDF : ∀ i j : Fin (rs.length + 1), DF i (π (f j)) = if j = i then 1 else 0) :
    False := by
  let μ := (Algebra.TensorProduct.lmul' ℝ (S := A)).toRingHom
  let P := Ideal.comap μ m
  let Am := Localization m.primeCompl
  let S := Localization P.primeCompl
  let hsub : P.primeCompl ≤ Submonoid.comap μ m.primeCompl := fun x hx => by
    rw [Submonoid.mem_comap, Ideal.mem_primeCompl_iff]
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap] at hx
    exact hx
  let μP : S →+* Am := IsLocalization.map Am μ hsub
  let πm : Am →+* F := IsLocalization.lift hπ_unit
  let πS : S →+* F := πm.comp μP
  let n := rs.length + 1
  letI : Algebra A F := π.toRingHom.toAlgebra
  letI : IsScalarTower ℝ A F := IsScalarTower.of_algebraMap_eq (fun r => (π.commutes r).symm)
  let DA : Fin n → Derivation ℝ A F := fun i =>
    { toFun := fun a => DF i (π a)
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun r a => by
        change DF i (π (r • a)) = r • DF i (π a)
        rw [map_smul, (DF i).map_smul]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change DF i (π (a * b)) = a • DF i (π b) + b • DF i (π a)
        rw [map_mul, (DF i).leibniz]
        simp [smul_eq_mul, Algebra.smul_def]
        rfl }
  -- Keep rest of the proof inside `not_lodaySmooth_of_derivation`!
  let tildeD (D : Derivation ℝ A F) : A ⊗[ℝ] A →ₗ[ℝ] F :=
    TensorProduct.lift
      (LinearMap.mk₂ ℝ (fun a b : A => π a * D b)
        (fun a₁ a₂ b => by simp [map_add, add_mul])
        (fun r a b => by
          change π (r • a) * D b = r • (π a * D b)
          rw [map_smul, Algebra.smul_def, Algebra.smul_def]
          ring)
        (fun a b₁ b₂ => by simp [map_add, mul_add])
        (fun r a b => by
          change π a * D (r • b) = r • (π a * D b)
          rw [D.map_smul, Algebra.smul_def, Algebra.smul_def]
          ring))
  have htilde_tmul : ∀ (D : Derivation ℝ A F) (a b : A), tildeD D (a ⊗ₜ[ℝ] b) = π a * D b :=
    fun _ _ _ => rfl
  have htilde_mul : ∀ (D : Derivation ℝ A F) (u w : A ⊗[ℝ] A),
      tildeD D (u * w) = π (μ u) * tildeD D w + π (μ w) * tildeD D u := by
    intro D u w
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u₁ u₂ hu₁ hu₂ =>
      simp only [add_mul, map_add, hu₁, hu₂]
      ring
    | tmul a b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ =>
        simp only [mul_add, map_add, hw₁, hw₂]
        ring
      | tmul c d =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        simp only [htilde_tmul, μ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.lmul'_apply_tmul, map_mul]
        have hd : D (b * d) = π b * D d + π d * D b := by
          rw [D.leibniz]
          simp [smul_eq_mul, Algebra.smul_def]
          rfl
        rw [hd]
        ring
  have hker_zero : ∀ {w : A ⊗[ℝ] A} {s : P.primeCompl},
      μP (IsLocalization.mk' S w s) = 0 → π (μ w) = 0 := by
    intro w s h0
    rw [IsLocalization.map_mk'] at h0
    obtain ⟨t, ht0⟩ := (IsLocalization.mk'_eq_zero_iff (M := m.primeCompl) (S := Am) _ _).mp h0
    have hmul : π (t : A) * π (μ w) = 0 := by
      rw [← map_mul, ht0, map_zero]
    have htne : π (t : A) ≠ 0 := (isUnit_iff_ne_zero.mp (hπ_unit t))
    exact (mul_eq_zero.mp hmul).resolve_left htne
  have hhat_wd : ∀ (D : Derivation ℝ A F) {w₁ w₂ : A ⊗[ℝ] A} {s₁ s₂ : P.primeCompl},
      IsLocalization.mk' S w₁ s₁ = IsLocalization.mk' S w₂ s₂ →
      μP (IsLocalization.mk' S w₁ s₁) = 0 →
      (π (μ s₁))⁻¹ * tildeD D w₁ = (π (μ s₂))⁻¹ * tildeD D w₂ := by
    intro D w₁ w₂ s₁ s₂ heq h0
    have h01 : π (μ w₁) = 0 := hker_zero h0
    have h02 : π (μ w₂) = 0 := hker_zero (heq ▸ h0)
    obtain ⟨c, hc⟩ := IsLocalization.eq.mp heq
    have hceq : (c : A ⊗[ℝ] A) * (s₂ : A ⊗[ℝ] A) * w₁ = (c : A ⊗[ℝ] A) * (s₁ : A ⊗[ℝ] A) * w₂ := by
      simpa [mul_assoc] using hc
    have htilde_eq := congrArg (tildeD D) hceq
    rw [htilde_mul D ((c : A ⊗[ℝ] A) * s₂) w₁, htilde_mul D ((c : A ⊗[ℝ] A) * s₁) w₂,
      h01, h02, zero_mul, zero_mul, add_zero, add_zero] at htilde_eq
    have hcs1 : π (μ ((c : A ⊗[ℝ] A) * s₁)) = π (μ c) * π (μ s₁) := by rw [map_mul, map_mul]
    have hcs2 : π (μ ((c : A ⊗[ℝ] A) * s₂)) = π (μ c) * π (μ s₂) := by rw [map_mul, map_mul]
    rw [hcs1, hcs2] at htilde_eq
    have hne_c : π (μ c) ≠ 0 := isUnit_iff_ne_zero.mp (hπ_unit ⟨μ c, hsub c.2⟩)
    have hne_s1 : π (μ s₁) ≠ 0 := isUnit_iff_ne_zero.mp (hπ_unit ⟨μ s₁, hsub s₁.2⟩)
    have hne_s2 : π (μ s₂) ≠ 0 := isUnit_iff_ne_zero.mp (hπ_unit ⟨μ s₂, hsub s₂.2⟩)
    have htilde_eq' : π (μ s₂) * tildeD D w₁ = π (μ s₁) * tildeD D w₂ := by
      apply mul_left_cancel₀ hne_c
      linear_combination htilde_eq
    calc (π (μ s₁))⁻¹ * tildeD D w₁
        = (π (μ s₁))⁻¹ * ((π (μ s₂))⁻¹ * (π (μ s₂) * tildeD D w₁)) := by
          rw [← mul_assoc (π (μ s₂))⁻¹ (π (μ s₂)), inv_mul_cancel₀ hne_s2, one_mul]
      _ = (π (μ s₁))⁻¹ * ((π (μ s₂))⁻¹ * (π (μ s₁) * tildeD D w₂)) := by rw [htilde_eq']
      _ = (π (μ s₂))⁻¹ * tildeD D w₂ := by
          rw [mul_left_comm (π (μ s₁))⁻¹ (π (μ s₂))⁻¹, ← mul_assoc (π (μ s₁))⁻¹ (π (μ s₁)),
            inv_mul_cancel₀ hne_s1, one_mul]
  let hatD (D : Derivation ℝ A F) (z : S) : F :=
    (π (μ (IsLocalization.mk'_surjective P.primeCompl z).choose.2))⁻¹ *
      tildeD D (IsLocalization.mk'_surjective P.primeCompl z).choose.1
  have hhat_mk : ∀ (D : Derivation ℝ A F) (w : A ⊗[ℝ] A) (s : P.primeCompl),
      μP (IsLocalization.mk' S w s) = 0 →
      hatD D (IsLocalization.mk' S w s) = (π (μ s))⁻¹ * tildeD D w := by
    intro D w s h0
    exact (hhat_wd D (IsLocalization.mk'_surjective P.primeCompl (IsLocalization.mk' S w s)).choose_spec.symm h0).symm
  have hhat_add : ∀ (D : Derivation ℝ A F) {z₁ z₂ : S},
      z₁ ∈ RingHom.ker μP → z₂ ∈ RingHom.ker μP →
      hatD D (z₁ + z₂) = hatD D z₁ + hatD D z₂ := by
    intro D z₁ z₂ hz₁ hz₂
    obtain ⟨⟨w₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z₁
    obtain ⟨⟨w₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z₂
    have h1 : μP (IsLocalization.mk' S w₁ s₁) = 0 := hz₁
    have h2 : μP (IsLocalization.mk' S w₂ s₂) = 0 := hz₂
    have hsum : IsLocalization.mk' S w₁ s₁ + IsLocalization.mk' S w₂ s₂ =
        IsLocalization.mk' S (w₁ * (s₂ : A ⊗[ℝ] A) + w₂ * (s₁ : A ⊗[ℝ] A)) (s₁ * s₂) :=
      (IsLocalization.mk'_add w₁ w₂ s₁ s₂).symm
    have h12 : μP (IsLocalization.mk' S (w₁ * (s₂ : A ⊗[ℝ] A) + w₂ * (s₁ : A ⊗[ℝ] A)) (s₁ * s₂)) = 0 := by
      rw [← hsum, map_add, h1, h2, add_zero]
    have hlhs : hatD D (IsLocalization.mk' S w₁ s₁ + IsLocalization.mk' S w₂ s₂) =
        (π (μ (s₁ * s₂)))⁻¹ * tildeD D (w₁ * (s₂ : A ⊗[ℝ] A) + w₂ * (s₁ : A ⊗[ℝ] A)) :=
      (congrArg (hatD D) hsum).trans (hhat_mk D _ _ h12)
    have hr1 : hatD D (IsLocalization.mk' S w₁ s₁) = (π (μ s₁))⁻¹ * tildeD D w₁ := hhat_mk D w₁ s₁ h1
    have hr2 : hatD D (IsLocalization.mk' S w₂ s₂) = (π (μ s₂))⁻¹ * tildeD D w₂ := hhat_mk D w₂ s₂ h2
    rw [hlhs, hr1, hr2]
    rw [map_add, mul_comm w₁ (s₂ : A ⊗[ℝ] A), mul_comm w₂ (s₁ : A ⊗[ℝ] A),
      htilde_mul D (s₂ : A ⊗[ℝ] A) w₁, htilde_mul D (s₁ : A ⊗[ℝ] A) w₂,
      hker_zero h1, hker_zero h2, zero_mul, zero_mul, add_zero, add_zero]
    have hne1 : π (μ s₁) ≠ 0 := isUnit_iff_ne_zero.mp (hπ_unit ⟨μ s₁, hsub s₁.2⟩)
    have hne2 : π (μ s₂) ≠ 0 := isUnit_iff_ne_zero.mp (hπ_unit ⟨μ s₂, hsub s₂.2⟩)
    simp only [Submonoid.coe_mul, map_mul, mul_inv_rev]
    rw [mul_add]
    congr 1
    · calc (π (μ s₂))⁻¹ * (π (μ s₁))⁻¹ * (π (μ s₂) * tildeD D w₁)
          = (π (μ s₁))⁻¹ * ((π (μ s₂))⁻¹ * π (μ s₂)) * tildeD D w₁ := by ring
        _ = (π (μ s₁))⁻¹ * tildeD D w₁ := by rw [inv_mul_cancel₀ hne2, mul_one]
    · calc (π (μ s₂))⁻¹ * (π (μ s₁))⁻¹ * (π (μ s₁) * tildeD D w₂)
          = (π (μ s₂))⁻¹ * ((π (μ s₁))⁻¹ * π (μ s₁)) * tildeD D w₂ := by ring
        _ = (π (μ s₂))⁻¹ * tildeD D w₂ := by rw [inv_mul_cancel₀ hne1, mul_one]
  have hhat_smul : ∀ (D : Derivation ℝ A F) (u : S) {z : S},
      z ∈ RingHom.ker μP → hatD D (u * z) = πS u * hatD D z := by
    intro D u z hz
    obtain ⟨⟨w₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl u
    obtain ⟨⟨w₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have hz0 : μP (IsLocalization.mk' S w₂ s₂) = 0 := hz
    have hprod : IsLocalization.mk' S w₁ s₁ * IsLocalization.mk' S w₂ s₂ =
        IsLocalization.mk' S (w₁ * w₂) (s₁ * s₂) := by
      rw [IsLocalization.mk'_mul]
    have hp0 : μP (IsLocalization.mk' S (w₁ * w₂) (s₁ * s₂)) = 0 := by
      rw [← hprod, map_mul, hz0, mul_zero]
    have hlhs : hatD D (IsLocalization.mk' S w₁ s₁ * IsLocalization.mk' S w₂ s₂) =
        (π (μ (s₁ * s₂)))⁻¹ * tildeD D (w₁ * w₂) :=
      (congrArg (hatD D) hprod).trans (hhat_mk D _ _ hp0)
    have hr : hatD D (IsLocalization.mk' S w₂ s₂) = (π (μ s₂))⁻¹ * tildeD D w₂ := hhat_mk D w₂ s₂ hz0
    rw [hlhs, hr]
    rw [htilde_mul D w₁ w₂, hker_zero hz0, zero_mul, add_zero]
    have hπu : πS (IsLocalization.mk' S w₁ s₁) = π (μ w₁) * (π (μ s₁))⁻¹ := by
      simp only [πS, RingHom.comp_apply, μP, IsLocalization.map_mk', πm, IsLocalization.lift_mk',
        Ring.inverse_eq_inv, Units.val_inv_eq_inv_val, IsUnit.coe_liftRight]
      rfl
    rw [hπu]
    simp only [Submonoid.coe_mul, map_mul, mul_inv_rev]
    ring
  have hhat_lin : ∀ (c : Fin n → F) (z : S),
      let D : Derivation ℝ A F :=
        { toFun := fun a => ∑ i, c i * DA i a
          map_add' := fun a b => by simp [map_add, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r a => by
            change (∑ i, c i * DA i (r • a)) = r • (∑ i, c i * DA i a)
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(DA i).map_smul, mul_smul_comm]
          map_one_eq_zero' := by simp
          leibniz' := fun a b => by
            change (∑ i, c i * DA i (a * b)) =
              a • (∑ i, c i * DA i b) + b • (∑ i, c i * DA i a)
            simp only [(DA _).leibniz, smul_eq_mul, Algebra.smul_def, mul_add,
              Finset.sum_add_distrib]
            congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun i _ => by ring }
      hatD D z = ∑ i, c i * hatD (DA i) z := by
    intro c z D
    dsimp only [hatD]
    have htilde_sum : ∀ w : A ⊗[ℝ] A, tildeD D w = ∑ i, c i * tildeD (DA i) w := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w₁ w₂ hw₁ hw₂ => simp only [map_add, hw₁, hw₂, mul_add, Finset.sum_add_distrib]
      | tmul a b =>
        simp only [htilde_tmul]
        change π a * (∑ i, c i * DA i b) = ∑ i, c i * (π a * DA i b)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
    rw [htilde_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  let v : Fin n → (Fin rs.length → F) := fun i k => hatD (DA i) (rs.get k)
  have hli : ¬ LinearIndependent F v := by
    intro hlin
    have hle := hlin.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hli
  obtain ⟨c, hc_sum, j, hcj⟩ := hli
  let D : Derivation ℝ A F :=
    { toFun := fun a => ∑ i, c i * DA i a
      map_add' := fun a b => by simp [map_add, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        change (∑ i, c i * DA i (r • a)) = r • (∑ i, c i * DA i a)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(DA i).map_smul, mul_smul_comm]
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change (∑ i, c i * DA i (a * b)) =
          a • (∑ i, c i * DA i b) + b • (∑ i, c i * DA i a)
        simp only [(DA _).leibniz, smul_eq_mul, Algebra.smul_def, mul_add,
          Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun i _ => by ring }
  have hD_rs : ∀ z ∈ rs, hatD D z = 0 := by
    intro z hz
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hz
    have h1 := hhat_lin c (rs.get k)
    have h2 := congrFun hc_sum k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    exact h1.trans h2
  have hD_ker : ∀ z ∈ RingHom.ker μP, hatD D z = 0 := by
    intro z hz
    rw [← hrs] at hz
    change z ∈ Submodule.span S { r | r ∈ rs } at hz
    induction hz using Submodule.span_induction with
    | mem x hx => exact hD_rs x hx
    | zero =>
      have h0 : (0 : S) = IsLocalization.mk' S 0 (1 : P.primeCompl) :=
        (IsLocalization.mk'_zero (M := P.primeCompl) 1).symm
      rw [h0, hhat_mk D 0 1 (by simp)]
      simp
    | add x y hx hy ihx ihy =>
      have hx' : x ∈ RingHom.ker μP := hrs ▸ hx
      have hy' : y ∈ RingHom.ker μP := hrs ▸ hy
      rw [hhat_add D hx' hy', ihx, ihy, add_zero]
    | smul u x hx ihx =>
      have hx' : x ∈ RingHom.ker μP := hrs ▸ hx
      rw [smul_eq_mul, hhat_smul D u hx', ihx, mul_zero]
  let wj : A ⊗[ℝ] A := 1 ⊗ₜ[ℝ] f j - f j ⊗ₜ[ℝ] 1
  let zj : S := algebraMap (A ⊗[ℝ] A) S wj
  have hzj : zj ∈ RingHom.ker μP := by
    change μP (algebraMap (A ⊗[ℝ] A) S wj) = 0
    rw [IsLocalization.map_eq]
    have hμw : μ wj = 0 := by
      simp [wj, μ, Algebra.TensorProduct.lmul'_apply_tmul]
    rw [hμw, map_zero]
  have h0j := hD_ker zj hzj
  have hzj_mk : zj = IsLocalization.mk' S wj (1 : P.primeCompl) :=
    (IsLocalization.mk'_one (M := P.primeCompl) S wj).symm
  rw [hzj_mk, hhat_mk D wj 1 (hzj_mk ▸ hzj)] at h0j
  have htilde_wj : tildeD D wj = D (f j) := by
    simp only [wj, map_sub, htilde_tmul, map_one, one_mul, Derivation.map_one_eq_zero, mul_zero,
      sub_zero]
  have hμ1 : π (μ (1 : P.primeCompl)) = 1 := by simp [μ]
  rw [hμ1, inv_one, one_mul, htilde_wj] at h0j
  have hDj : D (f j) = c j := by
    change ∑ i, c i * DF i (π (f j)) = c j
    rw [Finset.sum_eq_single j]
    · rw [hDF j j, if_pos rfl, mul_one]
    · intro i _ hij
      rw [hDF i j, if_neg hij.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  exact hcj (hDj.symm.trans h0j)

end OMA.P_mo_294146

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_294146.main) := by
  intro hmain
  haveI : IsManifold (𝓡 1) ∞ Circle := (inferInstance : IsManifold (𝓡 1) ω Circle).of_le le_top
  let A := C^∞⟮(𝓡 1), Circle; ℝ⟯
  let hA := hmain (E := EuclideanSpace ℝ (Fin 1)) (H := EuclideanSpace ℝ (Fin 1))
    (M := Circle) (𝓡 1)
  let ev1 : A →ₐ[ℝ] ℝ :=
    { toFun := fun f => f 1
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let m : Ideal A := RingHom.ker ev1.toRingHom
  have hm_surj : Function.Surjective ev1.toRingHom := fun r => ⟨algebraMap ℝ A r, rfl⟩
  haveI : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev1.toRingHom hm_surj
  obtain ⟨rs, _, hrs⟩ := hA m
  let F := FractionRing (PowerSeries ℝ)
  let π : A →ₐ[ℝ] F :=
    (IsScalarTower.toAlgHom ℝ (PowerSeries ℝ) F).comp OMA.P_mo_294146.taylorPS
  have hπ_unit : ∀ s : m.primeCompl, IsUnit (π s) := by
    intro s
    rw [isUnit_iff_ne_zero]
    intro h0
    have hinj : Function.Injective (algebraMap (PowerSeries ℝ) F) :=
      IsFractionRing.injective (PowerSeries ℝ) F
    have hps : OMA.P_mo_294146.taylorPS s = 0 := hinj (by simpa [π] using h0)
    have hc := congrArg (PowerSeries.coeff (R := ℝ) 0) hps
    simp only [OMA.P_mo_294146.taylorPS, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, PowerSeries.coeff_mk, map_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, iteratedDeriv_zero, OMA.P_mo_294146.toRealFun, Circle.exp_zero] at hc
    have hmem : (s : A) ∈ m := by
      change ev1 (s : A) = 0
      exact hc
    exact s.2 hmem
  let n := rs.length + 1
  let p : Fin n → ℕ := fun i => Nat.nth Nat.Prime i
  let f : Fin n → A := fun i => OMA.P_mo_294146.circleFun (Real.log (p i : ℝ))
  let t : Fin n → F := fun i => π (f i)
  have ht : AlgebraicIndependent ℝ t := OMA.P_mo_294146.algebraicIndependent_circleFuns n
  have hD_exists : ∀ i : Fin n, ∃ D : Derivation ℝ F F, ∀ j : Fin n,
      D (t j) = if j = i then 1 else 0 :=
    fun i => OMA.P_mo_294146.exists_derivation_of_algebraicIndependent t ht i
  choose DF hDF using hD_exists
  exact OMA.P_mo_294146.not_lodaySmooth_of_derivation m π hπ_unit rs hrs f DF hDF

