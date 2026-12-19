import OMAStatements.S_mo_19933

open OMA.S_mo_19933

namespace OMA.P_mo_19933

open Set Filter Polynomial
open scoped Topology IntermediateField nonZeroDivisors

private lemma exp_add_int_mul_period (w : ℂ) (n : ℤ) :
    Complex.exp (w + (n : ℂ) * period) = Complex.exp w := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  unfold period
  ring

private lemma solution_ne_zero (a α w : ℂ) : solution a α w ≠ 0 :=
  Complex.exp_ne_zero _

private lemma multiplier_ne_zero (α : ℂ) (n : ℤ) : multiplier α n ≠ 0 :=
  Complex.exp_ne_zero _

private lemma solution_add_int_mul_period (a α w : ℂ) (n : ℤ) :
    solution a α (w + (n : ℂ) * period) = solution a α w * multiplier α n := by
  unfold solution multiplier
  rw [exp_add_int_mul_period, mul_add, ← add_assoc, Complex.exp_add]

private lemma localCoordinate_add_int_mul_period (w z : ℂ) (n : ℤ) :
    localCoordinate (w + (n : ℂ) * period) z = localCoordinate w z + (n : ℂ) * period := by
  unfold localCoordinate
  rw [exp_add_int_mul_period]
  ring

private lemma exp_localCoordinate (w z : ℂ) (hz : z ≠ 0) :
    Complex.exp (localCoordinate w z) = z := by
  unfold localCoordinate
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero hz (Complex.exp_ne_zero w)),
    mul_div_cancel₀ _ (Complex.exp_ne_zero w)]

private lemma localCoordinate_exp (w v : ℂ)
    (h1 : -Real.pi < (v - w).im) (h2 : (v - w).im ≤ Real.pi) :
    localCoordinate w (Complex.exp v) = v := by
  unfold localCoordinate
  rw [← Complex.exp_sub, Complex.log_exp h1 h2]
  ring

private lemma hasDerivAt_solution_localCoordinate (a α w z : ℂ)
    (hz : z / Complex.exp w ∈ Complex.slitPlane) :
    HasDerivAt (fun u => solution a α (localCoordinate w u))
      ((a + α / z) * solution a α (localCoordinate w z)) z := by
  have hdiv_ne : z / Complex.exp w ≠ 0 := Complex.slitPlane_ne_zero hz
  have hz0 : z ≠ 0 := fun h => hdiv_ne (by simp [h])
  have hdiv : HasDerivAt (fun u : ℂ => u / Complex.exp w) (1 / Complex.exp w) z :=
    (hasDerivAt_id z).div_const (Complex.exp w)
  have hlog : HasDerivAt (fun u : ℂ => Complex.log (u / Complex.exp w))
      ((z / Complex.exp w)⁻¹ * (1 / Complex.exp w)) z :=
    HasDerivAt.comp z (Complex.hasDerivAt_log hz) hdiv
  have hloc : HasDerivAt (fun u : ℂ => localCoordinate w u) (1 / z) z := by
    have h1 := hlog.const_add w
    have heq : (z / Complex.exp w)⁻¹ * (1 / Complex.exp w) = 1 / z := by
      have hexp : Complex.exp w ≠ 0 := Complex.exp_ne_zero w
      field_simp [hz0, hexp]
    rw [heq] at h1
    exact h1
  have hexp_loc : HasDerivAt (fun u : ℂ => Complex.exp (localCoordinate w u)) 1 z := by
    have h1 := hloc.cexp
    rw [exp_localCoordinate w z hz0, mul_one_div_cancel hz0] at h1
    exact h1
  have harg : HasDerivAt (fun u : ℂ => a * Complex.exp (localCoordinate w u) +
      α * localCoordinate w u) (a + α / z) z := by
    have h1 := (hexp_loc.const_mul a).add (hloc.const_mul α)
    have heq : a * 1 + α * (1 / z) = a + α / z := by ring
    rw [heq] at h1
    exact h1
  have hsol := harg.cexp
  rw [mul_comm] at hsol
  exact hsol

private lemma deriv_inv_mul_eq_infinityCoefficient (a α u : ℂ) (hu : u ≠ 0) :
    deriv (fun v : ℂ => v⁻¹) u * (a + α / u⁻¹) = infinityCoefficient a α u := by
  rw [(hasDerivAt_inv hu).deriv]
  unfold infinityCoefficient
  ring

private lemma not_exists_tendsto_infinityCoefficient (a α : ℂ) (ha : a ≠ 0) :
    ¬ ∃ b : ℂ, Tendsto (fun u : ℂ => u * infinityCoefficient a α u)
      (𝓝[≠] (0 : ℂ)) (𝓝 b) := by
  rintro ⟨b, hb⟩
  have hid : Tendsto (fun u : ℂ => u) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hmul : Tendsto (fun u : ℂ => u * (u * infinityCoefficient a α u))
      (𝓝[≠] (0 : ℂ)) (𝓝 (0 * b)) := hid.mul hb
  rw [zero_mul] at hmul
  have hconst : Tendsto (fun u : ℂ => -a - α * u) (𝓝[≠] (0 : ℂ)) (𝓝 (-a - α * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hid)
  simp only [mul_zero, sub_zero] at hconst
  have heq : (fun u : ℂ => u * (u * infinityCoefficient a α u)) =ᶠ[𝓝[≠] (0 : ℂ)]
      (fun u : ℂ => -a - α * u) := by
    filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
    unfold infinityCoefficient
    field_simp [hu]
    ring
  have h0 : Tendsto (fun u : ℂ => -a - α * u) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) :=
    hmul.congr' heq
  have hEq : (-a : ℂ) = 0 := tendsto_nhds_unique hconst h0
  exact ha (neg_eq_zero.mp hEq)

private lemma multiplier_injective (α : ℂ) (hα : α.im ≠ 0) :
    Function.Injective (multiplier α) := by
  intro m n hmn
  have hnorm : ‖multiplier α m‖ = ‖multiplier α n‖ := congrArg norm hmn
  simp only [multiplier, Complex.norm_exp] at hnorm
  have hre : (α * ((m : ℂ) * period)).re = (α * ((n : ℂ) * period)).re :=
    Real.exp_injective hnorm
  have hcalc : ∀ k : ℤ, (α * ((k : ℂ) * period)).re = -(α.im * (2 * Real.pi * (k : ℝ))) := by
    intro k
    unfold period
    simp [Complex.mul_re, Complex.mul_im]
    exact Or.inl (by ring)
  rw [hcalc m, hcalc n] at hre
  have h1 : α.im * (2 * Real.pi * (m : ℝ)) = α.im * (2 * Real.pi * (n : ℝ)) :=
    neg_injective hre
  have h2 : 2 * Real.pi * (m : ℝ) = 2 * Real.pi * (n : ℝ) := mul_left_cancel₀ hα h1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h3 : (m : ℝ) = (n : ℝ) := mul_left_cancel₀ hpi h2
  exact Int.cast_injective h3

private lemma range_continuationScalar (a α w : ℂ) :
    Set.range (continuationScalar a α w) = Set.range (multiplier α) := by
  ext c
  constructor
  · rintro ⟨γ, rfl⟩
    have hlift := congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ w γ.source) 1
    have hbase : base (liftedEndpoint w γ) = base w := by
      simpa [liftedEndpoint, base] using hlift.trans γ.target
    have hexp : Complex.exp (liftedEndpoint w γ) = Complex.exp w :=
      congrArg Subtype.val hbase
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨n, ?_⟩
    have hpt : liftedEndpoint w γ = w + (n : ℂ) * period := by
      unfold period
      rw [hn]
    unfold continuationScalar
    rw [hpt, solution_add_int_mul_period, mul_div_cancel_left₀ _ (solution_ne_zero a α w)]
  · rintro ⟨n, rfl⟩
    let Γ : C(unitInterval, ℂ) :=
      ⟨fun t => w + ((t : ℝ) : ℂ) * ((n : ℂ) * period), by fun_prop⟩
    let γ : Path (base w) (base w) :=
      { toFun := fun t => base (Γ t)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact Complex.continuous_exp.comp Γ.continuous
        source' := by
          apply Subtype.ext
          change Complex.exp (w + ((0 : ℝ) : ℂ) * ((n : ℂ) * period)) = Complex.exp w
          simp
        target' := by
          apply Subtype.ext
          change Complex.exp (w + ((1 : ℝ) : ℂ) * ((n : ℂ) * period)) = Complex.exp w
          simpa using exp_add_int_mul_period w n }
    have hΓ : Γ = Complex.isCoveringMap_exp.liftPath γ w γ.source :=
      (Complex.isCoveringMap_exp.eq_liftPath_iff' (γ := γ) (e := w) (γ_0 := γ.source)).mpr
        ⟨rfl, by
          change w + ((0 : ℝ) : ℂ) * ((n : ℂ) * period) = w
          simp⟩
    have hend : liftedEndpoint w γ = w + (n : ℂ) * period := by
      unfold liftedEndpoint
      rw [← hΓ]
      change w + ((1 : ℝ) : ℂ) * ((n : ℂ) * period) = w + (n : ℂ) * period
      simp
    refine ⟨γ, ?_⟩
    unfold continuationScalar
    rw [hend, solution_add_int_mul_period, mul_div_cancel_left₀ _ (solution_ne_zero a α w)]

private lemma continuationScalar_homotopic (a α w : ℂ)
    (γ η : Path (base w) (base w)) (h : γ.Homotopic η) :
    continuationScalar a α w γ = continuationScalar a α w η := by
  have h1 : liftedEndpoint w γ = liftedEndpoint w η :=
    Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel h w γ.source η.source
  unfold continuationScalar
  rw [h1]

private lemma polynomial_eq_zero_of_infinite_roots {K : Type*} [Field K]
    (p : Polynomial K) {S : Set K} (hS : S.Infinite) (h : ∀ c ∈ S, p.eval c = 0) :
    p = 0 := by
  classical
  by_contra hp
  have hsub : S ⊆ (p.roots.toFinset : Set K) := by
    intro c hc
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot]
    exact h c hc
  exact hS ((p.roots.toFinset.finite_toSet).subset hsub)

-- Section 2: Derivation meromorphicD

set_option synthInstance.maxHeartbeats 250000 in
private lemma meromorphicDual_efrac (f : Entire) :
    meromorphicDual (efrac f) = meromorphicDualOnEntire f :=
  IsLocalization.lift_eq (M := Entire⁰) _ f

set_option synthInstance.maxHeartbeats 250000 in
private lemma meromorphicDual_fst (u : Meromorphic) :
    (meromorphicDual u).fst = u := by
  letI : Module Meromorphicᵐᵒᵖ Meromorphic := Semiring.toOppositeModule
  letI : IsCentralScalar Meromorphic Meromorphic := CommSemigroup.isCentralScalar
  let φ : Meromorphic →+* Meromorphic :=
    (TrivSqZeroExt.fstHom Meromorphic Meromorphic Meromorphic).toRingHom.comp meromorphicDual
  have hφ : φ = RingHom.id Meromorphic := by
    apply IsLocalization.ringHom_ext Entire⁰
    ext f
    change (meromorphicDual (efrac f)).fst = efrac f
    rw [meromorphicDual_efrac]
    rfl
  exact congrFun (congrArg DFunLike.coe hφ) u

private lemma meromorphicD_efrac (f : Entire) :
    meromorphicD (efrac f) = efrac (entireD f) := by
  unfold meromorphicD
  rw [meromorphicDual_efrac]
  rfl

private lemma meromorphicD_zero : meromorphicD 0 = 0 := by
  unfold meromorphicD
  rw [meromorphicDual.map_zero]
  rfl

private lemma meromorphicD_one : meromorphicD 1 = 0 := by
  unfold meromorphicD
  rw [meromorphicDual.map_one]
  rfl

private lemma meromorphicD_add (u v : Meromorphic) :
    meromorphicD (u + v) = meromorphicD u + meromorphicD v := by
  unfold meromorphicD
  rw [meromorphicDual.map_add]
  rfl

private lemma meromorphicD_neg (u : Meromorphic) :
    meromorphicD (-u) = -meromorphicD u := by
  have h : meromorphicD (u + -u) = 0 := by
    rw [add_neg_cancel, meromorphicD_zero]
  rw [meromorphicD_add] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma meromorphicD_sub (u v : Meromorphic) :
    meromorphicD (u - v) = meromorphicD u - meromorphicD v := by
  rw [sub_eq_add_neg, meromorphicD_add, meromorphicD_neg, ← sub_eq_add_neg]

set_option synthInstance.maxHeartbeats 250000 in
private lemma meromorphicD_mul (u v : Meromorphic) :
    meromorphicD (u * v) = u * meromorphicD v + meromorphicD u * v := by
  letI : Module Meromorphicᵐᵒᵖ Meromorphic := Semiring.toOppositeModule
  letI : IsCentralScalar Meromorphic Meromorphic := CommSemigroup.isCentralScalar
  unfold meromorphicD
  rw [map_mul, TrivSqZeroExt.snd_mul, meromorphicDual_fst, meromorphicDual_fst]
  simp [smul_eq_mul, mul_comm]

private lemma meromorphicD_inv (u : Meromorphic) :
    meromorphicD u⁻¹ = -meromorphicD u / u ^ 2 := by
  by_cases hu : u = 0
  · subst hu
    simp [meromorphicD_zero]
  · have h1 : meromorphicD (u * u⁻¹) = 0 := by
      rw [mul_inv_cancel₀ hu, meromorphicD_one]
    rw [meromorphicD_mul] at h1
    have h2 : u * meromorphicD u⁻¹ = -(meromorphicD u * u⁻¹) := eq_neg_of_add_eq_zero_left h1
    have h3 : meromorphicD u⁻¹ = u⁻¹ * -(meromorphicD u * u⁻¹) := by
      rw [← h2, inv_mul_cancel_left₀ hu]
    rw [h3]
    field_simp [hu]

private lemma meromorphicD_div (u v : Meromorphic) :
    meromorphicD (u / v) = (meromorphicD u * v - u * meromorphicD v) / v ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    simp [meromorphicD_zero]
  · rw [div_eq_mul_inv, meromorphicD_mul, meromorphicD_inv]
    field_simp [hv]
    ring

private lemma algebraMap_complex_meromorphic (c : ℂ) :
    algebraMap ℂ Meromorphic c = efrac (algebraMap ℂ Entire c) :=
  IsScalarTower.algebraMap_apply ℂ Entire Meromorphic c

private lemma meromorphicD_algebraMap (c : ℂ) :
    meromorphicD (algebraMap ℂ Meromorphic c) = 0 := by
  rw [algebraMap_complex_meromorphic, meromorphicD_efrac]
  have h : entireD (algebraMap ℂ Entire c) = 0 := by
    apply Subtype.ext
    funext z
    change Complex.exp (-z) * deriv (fun _ : ℂ => c) z = 0
    simp
  rw [h, map_zero]

private lemma meromorphicD_eq_zero_iff_meromorphic (u : Meromorphic) :
    meromorphicD u = 0 ↔ ∃ c : ℂ, u = algebraMap ℂ Meromorphic c := by
  constructor
  · intro hu
    obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := Entire) u
    have hg0 : g ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hg
    have heg0 : efrac g ≠ 0 := fun h =>
      hg0 (IsFractionRing.injective Entire Meromorphic (h.trans efrac.map_zero.symm))
    rw [meromorphicD_div, meromorphicD_efrac, meromorphicD_efrac] at hu
    have hnum : efrac (entireD f) * efrac g - efrac f * efrac (entireD g) = 0 :=
      (div_eq_zero_iff.mp hu).resolve_right (pow_ne_zero 2 heg0)
    have hnum' : efrac (entireD f * g) = efrac (f * entireD g) := by
      rw [map_mul, map_mul]
      exact sub_eq_zero.mp hnum
    have hfg : entireD f * g = f * entireD g := IsFractionRing.injective Entire Meromorphic hnum'
    have hderiv : ∀ z : ℂ, deriv f.val z * g.val z - f.val z * deriv g.val z = 0 := by
      intro z
      have hz := congrArg (fun h : Entire => h.val z) hfg
      change Complex.exp (-z) * deriv f.val z * g.val z =
        f.val z * (Complex.exp (-z) * deriv g.val z) at hz
      have hz' : Complex.exp (-z) * (deriv f.val z * g.val z - f.val z * deriv g.val z) = 0 := by
        linear_combination hz
      exact (mul_eq_zero.mp hz').resolve_left (Complex.exp_ne_zero (-z))
    have hex : ∃ z₀ : ℂ, g.val z₀ ≠ 0 := by
      by_contra! hall
      exact hg0 (Subtype.ext (funext hall))
    obtain ⟨z₀, hz₀⟩ := hex
    have hopen : IsOpen {z : ℂ | g.val z ≠ 0} :=
      isOpen_ne.preimage g.property.continuous
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
    have hq_diff : DifferentiableOn ℂ (fun z => f.val z / g.val z) (Metric.ball z₀ r) := by
      intro z hz
      exact ((f.property z).div (g.property z) (hball hz)).differentiableWithinAt
    have hq_deriv : ∀ z ∈ Metric.ball z₀ r, deriv (fun w => f.val w / g.val w) z = 0 := by
      intro z hz
      have hd : HasDerivAt (fun w => f.val w / g.val w)
          ((deriv f.val z * g.val z - f.val z * deriv g.val z) / g.val z ^ 2) z :=
        (f.property z).hasDerivAt.div (g.property z).hasDerivAt (hball hz)
      rw [hd.deriv, hderiv z, zero_div]
    have hconst : ∀ z ∈ Metric.ball z₀ r, f.val z / g.val z = f.val z₀ / g.val z₀ := by
      intro z hz
      exact (Metric.isOpen_ball).is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
        hq_diff hq_deriv hz (Metric.mem_ball_self hr)
    let c : ℂ := f.val z₀ / g.val z₀
    have hev : f.val =ᶠ[𝓝 z₀] (fun z => c * g.val z) := by
      filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
      have hcz := hconst z hz
      exact (div_eq_iff (hball hz)).mp hcz
    have heq_fun : f.val = fun z => c * g.val z := by
      apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ)
      · exact fun w _ => (show Differentiable ℂ f.val from f.property).analyticAt w
      · exact fun w _ => ((differentiable_const c).mul g.property).analyticAt w
      · exact hev
    have hf_eq : f = algebraMap ℂ Entire c * g := Subtype.ext heq_fun
    refine ⟨c, ?_⟩
    rw [hf_eq, map_mul, mul_div_cancel_right₀ _ heg0, algebraMap_complex_meromorphic]
  · rintro ⟨c, rfl⟩
    exact meromorphicD_algebraMap c

-- Section 3: Base field, PV field, coordinate and solution

private lemma meromorphicCoordinate_ne_zero : meromorphicCoordinate ≠ 0 := by
  intro h
  have h1 : entireCoordinate = 0 :=
    IsFractionRing.injective Entire Meromorphic (h.trans efrac.map_zero.symm)
  have h2 := congrArg (fun f : Entire => f.val 0) h1
  change Complex.exp 0 = 0 at h2
  exact Complex.exp_ne_zero 0 h2

private lemma meromorphicD_coordinate : meromorphicD meromorphicCoordinate = 1 := by
  unfold meromorphicCoordinate
  rw [meromorphicD_efrac]
  have h : entireD entireCoordinate = 1 := by
    apply Subtype.ext
    funext z
    change Complex.exp (-z) * deriv Complex.exp z = 1
    rw [Complex.deriv_exp, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [h, map_one]

private lemma transcendental_meromorphicCoordinate :
    Transcendental ℂ meromorphicCoordinate := by
  intro halg
  obtain ⟨p, hp0, hpeval⟩ := halg
  have h1 : efrac (Polynomial.aeval entireCoordinate p) = 0 := by
    have hcomp : Polynomial.aeval meromorphicCoordinate p =
        efrac (Polynomial.aeval entireCoordinate p) := by
      change Polynomial.aeval ((IsScalarTower.toAlgHom ℂ Entire Meromorphic) entireCoordinate) p =
        (IsScalarTower.toAlgHom ℂ Entire Meromorphic) (Polynomial.aeval entireCoordinate p)
      exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℂ Entire Meromorphic)
        entireCoordinate p
    rw [← hcomp]
    exact hpeval
  have h2 : Polynomial.aeval entireCoordinate p = 0 :=
    IsFractionRing.injective Entire Meromorphic (h1.trans efrac.map_zero.symm)
  have h3 : ∀ z : ℂ, p.eval (Complex.exp z) = 0 := by
    intro z
    let ev : Entire →ₐ[ℂ] ℂ :=
      { toFun := fun f => f.val z
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have := congrArg ev h2
    rw [map_zero, ← Polynomial.aeval_algHom_apply] at this
    change Polynomial.aeval (Complex.exp z) p = 0 at this
    simpa using this
  have hinf : (Set.range Complex.exp).Infinite := by
    have hsub : Set.range (fun n : ℕ => ((n : ℂ) + 1)) ⊆ Set.range Complex.exp := by
      rintro _ ⟨n, rfl⟩
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact ⟨Complex.log ((n : ℂ) + 1), Complex.exp_log hn⟩
    refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
    intro m n hmn
    exact Nat.cast_injective (add_right_cancel hmn)
  exact hp0 (polynomial_eq_zero_of_infinite_roots p hinf (by rintro _ ⟨z, rfl⟩; exact h3 z))

private lemma exists_ratFunc_equiv_baseField :
    ∃ e : RatFunc ℂ ≃ₐ[ℂ] ↥baseField, e RatFunc.X = baseCoordinate := by
  refine ⟨RatFunc.algEquivOfTranscendental meromorphicCoordinate
    transcendental_meromorphicCoordinate, ?_⟩
  apply Subtype.ext
  exact RatFunc.algEquivOfTranscendental_X meromorphicCoordinate
    transcendental_meromorphicCoordinate

private lemma meromorphicD_mem_baseField (x : ↥baseField) :
    meromorphicD x.val ∈ baseField := by
  let K : IntermediateField ℂ Meromorphic :=
    { carrier := {u | u ∈ baseField ∧ meromorphicD u ∈ baseField}
      mul_mem' := by
        rintro u v ⟨hu, hdu⟩ ⟨hv, hdv⟩
        refine ⟨baseField.mul_mem hu hv, ?_⟩
        rw [meromorphicD_mul]
        exact baseField.add_mem (baseField.mul_mem hu hdv) (baseField.mul_mem hdu hv)
      one_mem' := ⟨baseField.one_mem, by rw [meromorphicD_one]; exact baseField.zero_mem⟩
      add_mem' := by
        rintro u v ⟨hu, hdu⟩ ⟨hv, hdv⟩
        refine ⟨baseField.add_mem hu hv, ?_⟩
        rw [meromorphicD_add]
        exact baseField.add_mem hdu hdv
      zero_mem' := ⟨baseField.zero_mem, by rw [meromorphicD_zero]; exact baseField.zero_mem⟩
      inv_mem' := by
        rintro u ⟨hu, hdu⟩
        refine ⟨baseField.inv_mem hu, ?_⟩
        rw [meromorphicD_inv]
        exact baseField.div_mem (baseField.neg_mem hdu) (baseField.pow_mem hu 2)
      algebraMap_mem' := fun c =>
        ⟨baseField.algebraMap_mem c, by rw [meromorphicD_algebraMap]; exact baseField.zero_mem⟩ }
  have hle : baseField ≤ K := by
    unfold baseField
    rw [IntermediateField.adjoin_le_iff]
    rintro u rfl
    exact ⟨baseCoordinate.property, by rw [meromorphicD_coordinate]; exact baseField.one_mem⟩
  exact (hle x.property).2

private lemma meromorphicSolution_ne_zero (a α : ℂ) : meromorphicSolution a α ≠ 0 := by
  intro h
  have h1 : entireSolution a α = 0 :=
    IsFractionRing.injective Entire Meromorphic (h.trans efrac.map_zero.symm)
  have h2 := congrArg (fun f : Entire => f.val 0) h1
  exact solution_ne_zero a α 0 h2

private lemma pvGenerator_ne_zero (a α : ℂ) : pvGenerator a α ≠ 0 := by
  intro h
  exact meromorphicSolution_ne_zero a α (congrArg Subtype.val h)

private lemma meromorphicD_solution (a α : ℂ) :
    meromorphicD (pvGenerator a α).val =
      (baseCoefficient a α).val * (pvGenerator a α).val := by
  change meromorphicD (meromorphicSolution a α) =
    (algebraMap ℂ Meromorphic a + algebraMap ℂ Meromorphic α / meromorphicCoordinate) *
      meromorphicSolution a α
  have hent : entireCoordinate * entireD (entireSolution a α) =
      (algebraMap ℂ Entire a * entireCoordinate + algebraMap ℂ Entire α) *
        entireSolution a α := by
    apply Subtype.ext
    funext z
    have hderiv : deriv (solution a α) z = (a * Complex.exp z + α) * solution a α z := by
      have h1 : HasDerivAt (fun w : ℂ => a * Complex.exp w + α * w) (a * Complex.exp z + α * 1) z :=
        ((Complex.hasDerivAt_exp z).const_mul a).add ((hasDerivAt_id z).const_mul α)
      rw [mul_one] at h1
      have h2 := h1.cexp
      rw [mul_comm] at h2
      exact h2.deriv
    change Complex.exp z * (Complex.exp (-z) * deriv (solution a α) z) =
      (a * Complex.exp z + α) * solution a α z
    rw [hderiv, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hfrac := congrArg efrac hent
  simp only [map_mul, map_add] at hfrac
  rw [← meromorphicD_efrac, ← algebraMap_complex_meromorphic, ← algebraMap_complex_meromorphic] at hfrac
  change meromorphicCoordinate * meromorphicD (meromorphicSolution a α) =
    (algebraMap ℂ Meromorphic a * meromorphicCoordinate + algebraMap ℂ Meromorphic α) *
      meromorphicSolution a α at hfrac
  have hcoord := meromorphicCoordinate_ne_zero
  apply mul_left_cancel₀ hcoord
  rw [hfrac]
  field_simp [hcoord]

private lemma meromorphicD_mem_pvField (a α : ℂ) (x : ↥(pvField a α)) :
    meromorphicD x.val ∈ pvField a α := by
  let L : IntermediateField ↥baseField Meromorphic :=
    { carrier := {u | u ∈ pvField a α ∧ meromorphicD u ∈ pvField a α}
      mul_mem' := by
        rintro u v ⟨hu, hdu⟩ ⟨hv, hdv⟩
        refine ⟨(pvField a α).mul_mem hu hv, ?_⟩
        rw [meromorphicD_mul]
        exact (pvField a α).add_mem ((pvField a α).mul_mem hu hdv) ((pvField a α).mul_mem hdu hv)
      one_mem' := ⟨(pvField a α).one_mem, by rw [meromorphicD_one]; exact (pvField a α).zero_mem⟩
      add_mem' := by
        rintro u v ⟨hu, hdu⟩ ⟨hv, hdv⟩
        refine ⟨(pvField a α).add_mem hu hv, ?_⟩
        rw [meromorphicD_add]
        exact (pvField a α).add_mem hdu hdv
      zero_mem' := ⟨(pvField a α).zero_mem, by rw [meromorphicD_zero]; exact (pvField a α).zero_mem⟩
      inv_mem' := by
        rintro u ⟨hu, hdu⟩
        refine ⟨(pvField a α).inv_mem hu, ?_⟩
        rw [meromorphicD_inv]
        exact (pvField a α).div_mem ((pvField a α).neg_mem hdu) ((pvField a α).pow_mem hu 2)
      algebraMap_mem' := fun b =>
        ⟨(pvField a α).algebraMap_mem b,
          (pvField a α).algebraMap_mem ⟨meromorphicD b.val, meromorphicD_mem_baseField b⟩⟩ }
  have hle : pvField a α ≤ L := by
    unfold pvField
    rw [IntermediateField.adjoin_le_iff]
    rintro u rfl
    refine ⟨(pvGenerator a α).property, ?_⟩
    change meromorphicD (pvGenerator a α).val ∈ pvField a α
    rw [meromorphicD_solution]
    exact (pvField a α).mul_mem ((pvField a α).algebraMap_mem (baseCoefficient a α))
      (pvGenerator a α).property
  exact (hle x.property).2

private lemma meromorphicD_eq_zero_iff_pvField (a α : ℂ) (x : ↥(pvField a α)) :
    meromorphicD x.val = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ ↥(pvField a α) c := by
  rw [meromorphicD_eq_zero_iff_meromorphic]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, Subtype.ext hc⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, rfl⟩

-- Section 4: Deck transformations, transcendence, and Galois group

private lemma deckOnField_efrac (t : ℂ) (f : Entire) :
    deckOnField t (efrac f) = efrac (deckOnEntire t f) := by
  unfold deckOnField IsFractionRing.ringEquivOfRingEquiv
  exact IsLocalization.ringEquivOfRingEquiv_eq _ f

private lemma deckOnField_algebraMap (t c : ℂ) :
    deckOnField t (algebraMap ℂ Meromorphic c) = algebraMap ℂ Meromorphic c := by
  rw [algebraMap_complex_meromorphic, deckOnField_efrac]
  rfl

private lemma deckOnField_coordinate (n : ℤ) :
    deckOnField ((n : ℂ) * period) meromorphicCoordinate = meromorphicCoordinate := by
  unfold meromorphicCoordinate
  rw [deckOnField_efrac]
  congr 1
  apply Subtype.ext
  funext z
  exact exp_add_int_mul_period z n

private lemma deckOnField_baseField (n : ℤ) (b : ↥baseField) :
    deckOnField ((n : ℂ) * period) b.val = b.val := by
  let K : IntermediateField ℂ Meromorphic :=
    { carrier := {u | deckOnField ((n : ℂ) * period) u = u}
      mul_mem' := by
        intro u v hu hv
        change deckOnField ((n : ℂ) * period) u = u at hu
        change deckOnField ((n : ℂ) * period) v = v at hv
        change deckOnField ((n : ℂ) * period) (u * v) = u * v
        rw [map_mul, hu, hv]
      one_mem' := map_one _
      add_mem' := by
        intro u v hu hv
        change deckOnField ((n : ℂ) * period) u = u at hu
        change deckOnField ((n : ℂ) * period) v = v at hv
        change deckOnField ((n : ℂ) * period) (u + v) = u + v
        rw [map_add, hu, hv]
      zero_mem' := map_zero _
      inv_mem' := by
        intro u hu
        change deckOnField ((n : ℂ) * period) u = u at hu
        change deckOnField ((n : ℂ) * period) u⁻¹ = u⁻¹
        rw [map_inv₀, hu]
      algebraMap_mem' := fun c => deckOnField_algebraMap ((n : ℂ) * period) c }
  have hle : baseField ≤ K := by
    unfold baseField
    rw [IntermediateField.adjoin_le_iff]
    rintro u rfl
    exact deckOnField_coordinate n
  exact hle b.property

private lemma deckOnField_solution (a α : ℂ) (n : ℤ) :
    deckOnField ((n : ℂ) * period) (meromorphicSolution a α) =
      algebraMap ℂ Meromorphic (multiplier α n) * meromorphicSolution a α := by
  unfold meromorphicSolution
  rw [deckOnField_efrac, algebraMap_complex_meromorphic, ← map_mul]
  congr 1
  apply Subtype.ext
  funext z
  change solution a α (z + (n : ℂ) * period) = multiplier α n * solution a α z
  rw [solution_add_int_mul_period, mul_comm]

private lemma transcendental_pvGenerator (a α : ℂ) (hα : α.im ≠ 0) :
    Transcendental ↥baseField (meromorphicSolution a α) := by
  intro halg
  obtain ⟨p, hp0, hpeval⟩ := halg
  let q : Polynomial Meromorphic := p.map (algebraMap ↥baseField Meromorphic)
  have hq0 : q ≠ 0 := by
    intro hq
    exact hp0 ((Polynomial.map_eq_zero_iff (algebraMap ↥baseField Meromorphic).injective).mp hq)
  have hroot : ∀ n : ℤ, q.eval (algebraMap ℂ Meromorphic (multiplier α n) *
      meromorphicSolution a α) = 0 := by
    intro n
    let T : Meromorphic →+* Meromorphic := (deckOnField ((n : ℂ) * period)).toRingHom
    have hT := congrArg T hpeval
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at hT
    have hcomp : T.comp (algebraMap ↥baseField Meromorphic) = algebraMap ↥baseField Meromorphic := by
      ext b
      exact deckOnField_baseField n b
    rw [hcomp] at hT
    change Polynomial.eval₂ (algebraMap ↥baseField Meromorphic)
      (deckOnField ((n : ℂ) * period) (meromorphicSolution a α)) p = 0 at hT
    rw [deckOnField_solution, ← Polynomial.eval_map] at hT
    exact hT
  have hinf : (Set.range (fun n : ℤ =>
      algebraMap ℂ Meromorphic (multiplier α n) * meromorphicSolution a α)).Infinite := by
    refine Set.infinite_range_of_injective ?_
    intro m n hmn
    have h1 := mul_right_cancel₀ (meromorphicSolution_ne_zero a α) hmn
    have h2 := (algebraMap ℂ Meromorphic).injective h1
    exact multiplier_injective α hα h2
  exact hq0 (polynomial_eq_zero_of_infinite_roots q hinf (by rintro _ ⟨n, rfl⟩; exact hroot n))

private noncomputable def scalePolyEquiv {K : Type*} [Field K] (u : K) (hu : u ≠ 0) :
    Polynomial K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom
    (Polynomial.aeval (Polynomial.C u * Polynomial.X))
    (Polynomial.aeval (Polynomial.C u⁻¹ * Polynomial.X))
    (by
      apply Polynomial.algHom_ext
      simp [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← mul_assoc, ← Polynomial.C_mul,
        inv_mul_cancel₀ hu])
    (by
      apply Polynomial.algHom_ext
      simp [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ hu])

private noncomputable def scaleRatFuncEquiv {K : Type*} [Field K] (u : K) (hu : u ≠ 0) :
    RatFunc K ≃ₐ[K] RatFunc K :=
  IsFractionRing.algEquivOfAlgEquiv (scalePolyEquiv u hu)

private lemma scaleRatFuncEquiv_X {K : Type*} [Field K] (u : K) (hu : u ≠ 0) :
    scaleRatFuncEquiv u hu (RatFunc.X : RatFunc K) =
      algebraMap K (RatFunc K) u * RatFunc.X := by
  unfold scaleRatFuncEquiv
  rw [← RatFunc.algebraMap_X, IsFractionRing.algEquivOfAlgEquiv_algebraMap]
  have hX : scalePolyEquiv u hu Polynomial.X = Polynomial.C u * Polynomial.X := by
    simp [scalePolyEquiv]
  rw [hX, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rfl

private lemma differentialGalois_of_generator (a α c : ℂ)
    (σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α))
    (hgen : σ (pvGenerator a α) = algebraMap ℂ ↥(pvField a α) c * pvGenerator a α) :
    differentialGalois a α σ := by
  let Dpv : ↥(pvField a α) → ↥(pvField a α) :=
    fun x => ⟨meromorphicD x.val, meromorphicD_mem_pvField a α x⟩
  have hD_add : ∀ x y, Dpv (x + y) = Dpv x + Dpv y := fun x y =>
    Subtype.ext (meromorphicD_add x.val y.val)
  have hD_neg : ∀ x, Dpv (-x) = -Dpv x := fun x =>
    Subtype.ext (meromorphicD_neg x.val)
  have hD_mul : ∀ x y, Dpv (x * y) = x * Dpv y + Dpv x * y := fun x y =>
    Subtype.ext (meromorphicD_mul x.val y.val)
  have hD_inv : ∀ x, Dpv x⁻¹ = -Dpv x / x ^ 2 := fun x =>
    Subtype.ext (meromorphicD_inv x.val)
  have hD_zero : Dpv 0 = 0 := Subtype.ext meromorphicD_zero
  have hD_one : Dpv 1 = 0 := Subtype.ext meromorphicD_one
  let L : IntermediateField ↥baseField Meromorphic :=
    { carrier := {u | ∃ h : u ∈ pvField a α, σ (Dpv ⟨u, h⟩) = Dpv (σ ⟨u, h⟩)}
      mul_mem' := by
        rintro u v ⟨hu, hdu⟩ ⟨hv, hdv⟩
        refine ⟨(pvField a α).mul_mem hu hv, ?_⟩
        change σ (Dpv (⟨u, hu⟩ * ⟨v, hv⟩)) = Dpv (σ (⟨u, hu⟩ * ⟨v, hv⟩))
        rw [hD_mul, map_add, map_mul, map_mul, hdu, hdv, map_mul, hD_mul]
      one_mem' := ⟨(pvField a α).one_mem, by
        change σ (Dpv 1) = Dpv (σ 1)
        rw [hD_one, map_zero, map_one, hD_one]⟩
      add_mem' := by
        rintro u v ⟨hu, hdu⟩ ⟨hv, hdv⟩
        refine ⟨(pvField a α).add_mem hu hv, ?_⟩
        change σ (Dpv (⟨u, hu⟩ + ⟨v, hv⟩)) = Dpv (σ (⟨u, hu⟩ + ⟨v, hv⟩))
        rw [hD_add, map_add, hdu, hdv, map_add, hD_add]
      zero_mem' := ⟨(pvField a α).zero_mem, by
        change σ (Dpv 0) = Dpv (σ 0)
        rw [hD_zero, map_zero, hD_zero]⟩
      inv_mem' := by
        rintro u ⟨hu, hdu⟩
        refine ⟨(pvField a α).inv_mem hu, ?_⟩
        change σ (Dpv (⟨u, hu⟩⁻¹)) = Dpv (σ (⟨u, hu⟩⁻¹))
        rw [hD_inv, map_div₀, map_neg, map_pow, hdu, map_inv₀, hD_inv]
      algebraMap_mem' := fun b => by
        refine ⟨(pvField a α).algebraMap_mem b, ?_⟩
        have hdb : Dpv (algebraMap ↥baseField ↥(pvField a α) b) =
            algebraMap ↥baseField ↥(pvField a α) ⟨meromorphicD b.val, meromorphicD_mem_baseField b⟩ :=
          Subtype.ext rfl
        change σ (Dpv (algebraMap ↥baseField ↥(pvField a α) b)) =
          Dpv (σ (algebraMap ↥baseField ↥(pvField a α) b))
        rw [hdb, σ.commutes, σ.commutes, hdb] }
  have hle : pvField a α ≤ L := by
    unfold pvField
    rw [IntermediateField.adjoin_le_iff]
    rintro u rfl
    refine ⟨(pvGenerator a α).property, ?_⟩
    have hDgen : Dpv (pvGenerator a α) =
        algebraMap ↥baseField ↥(pvField a α) (baseCoefficient a α) * pvGenerator a α :=
      Subtype.ext (meromorphicD_solution a α)
    have hDalg : Dpv (algebraMap ℂ ↥(pvField a α) c) = 0 :=
      Subtype.ext (meromorphicD_algebraMap c)
    change σ (Dpv (pvGenerator a α)) = Dpv (σ (pvGenerator a α))
    rw [hDgen, map_mul, σ.commutes, hgen, hD_mul, hDalg, zero_mul, add_zero, hDgen]
    ring
  intro x y hxy
  have hy : y = Dpv x := Subtype.ext hxy
  rw [hy]
  obtain ⟨hx, hcomm⟩ := hle x.property
  exact congrArg Subtype.val hcomm

set_option synthInstance.maxHeartbeats 250000 in
private lemma exists_galois_aut (a α : ℂ) (hα : α.im ≠ 0) (c : ℂ) (hc : c ≠ 0) :
    ∃ σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α),
      differentialGalois a α σ ∧
      σ (pvGenerator a α) = algebraMap ℂ ↥(pvField a α) c * pvGenerator a α := by
  let e : RatFunc ↥baseField ≃ₐ[↥baseField] ↥(pvField a α) :=
    RatFunc.algEquivOfTranscendental (meromorphicSolution a α) (transcendental_pvGenerator a α hα)
  let cB : ↥baseField := algebraMap ℂ ↥baseField c
  have hcB : cB ≠ 0 := by
    intro h
    exact hc ((algebraMap ℂ ↥baseField).injective (h.trans (map_zero _).symm))
  let σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α) :=
    (e.symm.trans (scaleRatFuncEquiv cB hcB)).trans e
  have hgen : σ (pvGenerator a α) = algebraMap ℂ ↥(pvField a α) c * pvGenerator a α := by
    have hegen : e.symm (pvGenerator a α) = (RatFunc.X : RatFunc ↥baseField) := by
      exact RatFunc.algEquivOfTranscendental_symm_gen (meromorphicSolution a α)
        (transcendental_pvGenerator a α hα)
    have heX : e (RatFunc.X : RatFunc ↥baseField) = pvGenerator a α := by
      apply Subtype.ext
      exact RatFunc.algEquivOfTranscendental_X (meromorphicSolution a α)
        (transcendental_pvGenerator a α hα)
    change e (scaleRatFuncEquiv cB hcB (e.symm (pvGenerator a α))) = _
    rw [hegen, scaleRatFuncEquiv_X, map_mul, e.commutes, heX]
    rfl
  exact ⟨σ, differentialGalois_of_generator a α c σ hgen, hgen⟩

private lemma galois_aut_unique (a α : ℂ)
    (σ τ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α))
    (h : σ (pvGenerator a α) = τ (pvGenerator a α)) : σ = τ := by
  let L : IntermediateField ↥baseField Meromorphic :=
    { carrier := {u | ∃ hu : u ∈ pvField a α, σ ⟨u, hu⟩ = τ ⟨u, hu⟩}
      mul_mem' := by
        rintro u v ⟨hu, hsu⟩ ⟨hv, hsv⟩
        refine ⟨(pvField a α).mul_mem hu hv, ?_⟩
        change σ (⟨u, hu⟩ * ⟨v, hv⟩) = τ (⟨u, hu⟩ * ⟨v, hv⟩)
        rw [map_mul, map_mul, hsu, hsv]
      one_mem' := ⟨(pvField a α).one_mem, by change σ 1 = τ 1; rw [map_one, map_one]⟩
      add_mem' := by
        rintro u v ⟨hu, hsu⟩ ⟨hv, hsv⟩
        refine ⟨(pvField a α).add_mem hu hv, ?_⟩
        change σ (⟨u, hu⟩ + ⟨v, hv⟩) = τ (⟨u, hu⟩ + ⟨v, hv⟩)
        rw [map_add, map_add, hsu, hsv]
      zero_mem' := ⟨(pvField a α).zero_mem, by change σ 0 = τ 0; rw [map_zero, map_zero]⟩
      inv_mem' := by
        rintro u ⟨hu, hsu⟩
        refine ⟨(pvField a α).inv_mem hu, ?_⟩
        change σ (⟨u, hu⟩⁻¹) = τ (⟨u, hu⟩⁻¹)
        rw [map_inv₀, map_inv₀, hsu]
      algebraMap_mem' := fun b =>
        ⟨(pvField a α).algebraMap_mem b, by
          change σ (algebraMap ↥baseField ↥(pvField a α) b) =
            τ (algebraMap ↥baseField ↥(pvField a α) b)
          rw [σ.commutes, τ.commutes]⟩ }
  have hle : pvField a α ≤ L := by
    unfold pvField
    rw [IntermediateField.adjoin_le_iff]
    rintro u rfl
    exact ⟨(pvGenerator a α).property, h⟩
  ext x
  obtain ⟨_, hEq⟩ := hle x.property
  exact congrArg Subtype.val hEq

private lemma galois_aut_scales_generator (a α : ℂ)
    (σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α))
    (hσ : differentialGalois a α σ) :
    ∃ c : ℂ, c ≠ 0 ∧
      σ (pvGenerator a α) = algebraMap ℂ ↥(pvField a α) c * pvGenerator a α := by
  let y := pvGenerator a α
  have hy0 : y ≠ 0 := pvGenerator_ne_zero a α
  have hyval0 : y.val ≠ 0 := meromorphicSolution_ne_zero a α
  have hDy : meromorphicD y.val = (baseCoefficient a α).val * y.val :=
    meromorphicD_solution a α
  have hDσy : meromorphicD (σ y).val = (baseCoefficient a α).val * (σ y).val := by
    let dy : ↥(pvField a α) :=
      algebraMap ↥baseField ↥(pvField a α) (baseCoefficient a α) * y
    have hdy : dy.val = meromorphicD y.val := hDy.symm
    have hcomm := hσ y dy hdy
    rw [← hcomm]
    change (σ (algebraMap ↥baseField ↥(pvField a α) (baseCoefficient a α) * y)).val = _
    rw [map_mul, σ.commutes]
    rfl
  have hDquot : meromorphicD (σ y / y).val = 0 := by
    change meromorphicD ((σ y).val / y.val) = 0
    rw [meromorphicD_div, hDσy, hDy]
    ring
  obtain ⟨c, hc⟩ := (meromorphicD_eq_zero_iff_pvField a α (σ y / y)).mp hDquot
  have hσy : σ y = algebraMap ℂ ↥(pvField a α) c * y := by
    rw [← hc, div_mul_cancel₀ _ hy0]
  have hc0 : c ≠ 0 := by
    intro h0
    subst h0
    rw [map_zero, zero_mul] at hσy
    exact hy0 (σ.injective (hσy.trans (map_zero σ).symm))
  exact ⟨c, hc0, hσy⟩

private lemma galoisScalars_eq (a α : ℂ) (hα : α.im ≠ 0) :
    galoisScalars a α = {c : ℂ | c ≠ 0} := by
  ext c
  constructor
  · rintro ⟨σ, _, hgen⟩
    intro hc
    subst hc
    rw [map_zero, zero_mul] at hgen
    exact pvGenerator_ne_zero a α (σ.injective (hgen.trans (map_zero σ).symm))
  · intro hc
    exact exists_galois_aut a α hα c hc

private lemma exists_deck_galois_aut (a α : ℂ) (hα : α.im ≠ 0) (n : ℤ) :
    ∃ σ : ↥(pvField a α) ≃ₐ[↥baseField] ↥(pvField a α),
      differentialGalois a α σ ∧
      σ (pvGenerator a α) =
        algebraMap ℂ ↥(pvField a α) (multiplier α n) * pvGenerator a α ∧
      ∀ x : ↥(pvField a α),
        ((σ x : ↥(pvField a α)) : Meromorphic) =
          deckOnField ((n : ℂ) * period) (x : Meromorphic) := by
  obtain ⟨σ, hdiff, hgen⟩ := exists_galois_aut a α hα (multiplier α n) (multiplier_ne_zero α n)
  refine ⟨σ, hdiff, hgen, ?_⟩
  let L : IntermediateField ↥baseField Meromorphic :=
    { carrier := {u | ∃ hu : u ∈ pvField a α,
        (σ ⟨u, hu⟩ : ↥(pvField a α)).val = deckOnField ((n : ℂ) * period) u}
      mul_mem' := by
        rintro u v ⟨hu, hsu⟩ ⟨hv, hsv⟩
        refine ⟨(pvField a α).mul_mem hu hv, ?_⟩
        change (σ (⟨u, hu⟩ * ⟨v, hv⟩)).val = deckOnField ((n : ℂ) * period) (u * v)
        rw [map_mul, map_mul]
        exact congrArg₂ (· * ·) hsu hsv
      one_mem' := ⟨(pvField a α).one_mem, by
        change (σ 1).val = deckOnField ((n : ℂ) * period) 1
        rw [map_one, map_one]
        rfl⟩
      add_mem' := by
        rintro u v ⟨hu, hsu⟩ ⟨hv, hsv⟩
        refine ⟨(pvField a α).add_mem hu hv, ?_⟩
        change (σ (⟨u, hu⟩ + ⟨v, hv⟩)).val = deckOnField ((n : ℂ) * period) (u + v)
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hsu hsv
      zero_mem' := ⟨(pvField a α).zero_mem, by
        change (σ 0).val = deckOnField ((n : ℂ) * period) 0
        rw [map_zero, map_zero]
        rfl⟩
      inv_mem' := by
        rintro u ⟨hu, hsu⟩
        refine ⟨(pvField a α).inv_mem hu, ?_⟩
        change (σ (⟨u, hu⟩⁻¹)).val = deckOnField ((n : ℂ) * period) u⁻¹
        rw [map_inv₀, map_inv₀]
        exact congrArg Inv.inv hsu
      algebraMap_mem' := fun b =>
        ⟨(pvField a α).algebraMap_mem b, by
          change (σ (algebraMap ↥baseField ↥(pvField a α) b)).val =
            deckOnField ((n : ℂ) * period) b.val
          rw [σ.commutes]
          exact (deckOnField_baseField n b).symm⟩ }
  have hle : pvField a α ≤ L := by
    unfold pvField
    rw [IntermediateField.adjoin_le_iff]
    rintro u rfl
    refine ⟨(pvGenerator a α).property, ?_⟩
    change (σ (pvGenerator a α)).val = deckOnField ((n : ℂ) * period) (meromorphicSolution a α)
    rw [hgen, deckOnField_solution]
    rfl
  intro x
  obtain ⟨_, hx⟩ := hle x.property
  exact hx

end OMA.P_mo_19933

theorem OMA.solution : type_of% @OMA.S_mo_19933.main := by
  intro a α ha hα
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Complex.isCoveringMap_exp
  · exact OMA.P_mo_19933.exp_localCoordinate
  · exact OMA.P_mo_19933.localCoordinate_exp
  · exact OMA.P_mo_19933.hasDerivAt_solution_localCoordinate a α
  · exact OMA.P_mo_19933.deriv_inv_mul_eq_infinityCoefficient a α
  · exact OMA.P_mo_19933.not_exists_tendsto_infinityCoefficient a α ha
  · exact OMA.P_mo_19933.exists_ratFunc_equiv_baseField
  · exact OMA.P_mo_19933.meromorphicD_coordinate
  · exact OMA.P_mo_19933.meromorphicD_mem_baseField
  · exact OMA.P_mo_19933.meromorphicD_mem_pvField a α
  · exact OMA.P_mo_19933.pvGenerator_ne_zero a α
  · exact OMA.P_mo_19933.meromorphicD_solution a α
  · exact OMA.P_mo_19933.meromorphicD_eq_zero_iff_pvField a α
  · exact OMA.P_mo_19933.galoisScalars_eq a α hα
  · exact OMA.P_mo_19933.galois_aut_scales_generator a α
  · exact OMA.P_mo_19933.galois_aut_unique a α
  · exact OMA.P_mo_19933.range_continuationScalar a α
  · exact OMA.P_mo_19933.continuationScalar_homotopic a α
  · intro w z n
    rw [OMA.P_mo_19933.localCoordinate_add_int_mul_period,
      OMA.P_mo_19933.solution_add_int_mul_period]
  · exact OMA.P_mo_19933.exists_deck_galois_aut a α hα
  · intro w
    rw [OMA.P_mo_19933.range_continuationScalar, OMA.P_mo_19933.galoisScalars_eq a α hα]
    rintro _ ⟨n, rfl⟩
    exact OMA.P_mo_19933.multiplier_ne_zero α n
  · intro w p hp
    rw [OMA.P_mo_19933.range_continuationScalar] at hp
    exact OMA.P_mo_19933.polynomial_eq_zero_of_infinite_roots p
      (Set.infinite_range_of_injective (OMA.P_mo_19933.multiplier_injective α hα)) hp
