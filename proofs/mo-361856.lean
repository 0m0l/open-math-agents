import OMAStatements.S_mo_361856

open Finsupp Finset.HasAntidiagonal Filter Topology FormalMultilinearSeries
open scoped BigOperators

noncomputable section

namespace OMA.S_mo_361856

private lemma summable_univar (f : convergent Unit) :
    ∃ r : ℝ, 0 < r ∧ Summable (fun n ↦ ‖univarCoeff f n‖ * r ^ n) := by
  obtain ⟨r, hr, hf⟩ := f.2
  refine ⟨r, hr, ?_⟩
  have h := (Finsupp.uniqueEquiv ()).symm.summable_iff.mpr hf
  simpa [Function.comp_def, coeffWeight, PowerSeries.coeff, univarCoeff] using h

private lemma mem_conv_univar {f : PowerSeries ℂ} {r : ℝ} (hr : 0 < r)
    (hf : Summable (fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n)) : f ∈ convergent Unit := by
  refine ⟨r, hr, ?_⟩
  have h := (Finsupp.uniqueEquiv ()).symm.summable_iff.mp
    (show Summable ((coeffWeight r f) ∘ (Finsupp.uniqueEquiv ()).symm) from by
      simpa [Function.comp_def, coeffWeight, PowerSeries.coeff] using hf)
  exact h

private lemma conv_factor_univar {f : convergent Unit} {n : ℕ}
    (hn : ∀ m < n, univarCoeff f m = 0) :
    ∃ g : convergent Unit, (f : PowerSeries ℂ) = (g : PowerSeries ℂ) * PowerSeries.X ^ n := by
  obtain ⟨g, hg⟩ := (PowerSeries.X_pow_dvd_iff.mpr hn : PowerSeries.X ^ n ∣ (f : PowerSeries ℂ))
  obtain ⟨r, hr, hf⟩ := summable_univar f
  have hshift := hf.comp_injective (i := fun m : ℕ ↦ n + m) (fun _ _ h ↦ Nat.add_left_cancel h)
  -- Rewrite the tail of f using the shift by n, then divide its weight by r^n.
  have hscaled : Summable (fun m ↦ (‖PowerSeries.coeff m g‖ * r ^ m) * r ^ n) := by
    refine hshift.congr ?_
    intro m
    have hcm : univarCoeff f (n + m) = PowerSeries.coeff m g := by
      change PowerSeries.coeff (n + m) (f : PowerSeries ℂ) = PowerSeries.coeff m g
      rw [hg, mul_comm, add_comm n, PowerSeries.coeff_mul_X_pow]
    simp [hcm, pow_add, mul_assoc, mul_comm]
  refine ⟨⟨g, mem_conv_univar hr ?_⟩, by simpa [mul_comm] using hg⟩
  simpa only [mul_inv_cancel_right₀ (pow_ne_zero _ hr.ne')] using hscaled.mul_right ((r ^ n)⁻¹)

private lemma univar_series (f : convergent Unit) :
    HasFPowerSeriesAt (evalUnivar f) (ofScalars ℂ (univarCoeff f)) (0 : ℂ) := by
  obtain ⟨r, hr, hs⟩ := summable_univar f
  let r' : NNReal := ⟨r, hr.le⟩
  have hrad : (↑r' : ENNReal) ≤ (ofScalars ℂ (univarCoeff f)).radius := by
    apply le_radius_of_summable
    simp only [ofScalars_norm]
    exact hs
  exact ⟨r', (ofScalars ℂ (univarCoeff f)).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (by exact_mod_cast hr) hrad) |>.mono (by exact_mod_cast hr) hrad⟩

private lemma eval_mul (f g : convergent Unit) :
    evalUnivar (f * g) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ evalUnivar f z * evalUnivar g z := by
  obtain ⟨r, hr, hf⟩ := summable_univar f
  obtain ⟨s, hs, hg⟩ := summable_univar g
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (lt_min hr hs)] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  simp only [evalUnivar, ofScalars_sum_eq, smul_eq_mul]
  have hf' : Summable (fun n ↦ ‖univarCoeff f n * z ^ n‖) := by
    apply hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((lt_min_iff.mp hz).1.le) _)
      (norm_nonneg _)
  have hg' : Summable (fun n ↦ ‖univarCoeff g n * z ^ n‖) := by
    apply hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((lt_min_iff.mp hz).2.le) _)
      (norm_nonneg _)
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf' hg']
  congr 1
  funext n
  change PowerSeries.coeff n ((f : PowerSeries ℂ) * (g : PowerSeries ℂ)) * z ^ n = _
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, pow_add]
  unfold univarCoeff
  ring

private lemma univar_of_analytic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ g : convergent Unit, evalUnivar g =ᶠ[𝓝 (0 : ℂ)] f := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr, hpr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.radius_pos
  let g : PowerSeries ℂ := PowerSeries.mk p.coeff
  have hgr : g ∈ convergent Unit := by
    apply mem_conv_univar (r := r) (by exact_mod_cast hr)
    refine (p.summable_norm_mul_pow hpr).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [PowerSeries.coeff_mk]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    change ‖p n (fun _ ↦ 1)‖ ≤ ‖p n‖
    simpa only [norm_one, Finset.prod_const_one, mul_one] using (p n).le_opNorm (fun _ ↦ 1)
  refine ⟨⟨g, hgr⟩, ?_⟩
  filter_upwards [hp.eventually_hasSum] with z hz
  simp only [zero_add] at hz
  rw [evalUnivar, ofScalars_sum_eq, ← hz.tsum_eq]
  congr 1
  funext n
  change PowerSeries.coeff n g * z ^ n = _
  rw [PowerSeries.coeff_mk]
  unfold FormalMultilinearSeries.coeff
  have h := (p n).map_smul_univ (fun _ ↦ z) (fun _ ↦ 1)
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at h
  exact (mul_comm _ _).trans h.symm

private lemma eval_inj {f g : convergent Unit}
    (h : evalUnivar f =ᶠ[𝓝 (0 : ℂ)] evalUnivar g) : f = g := by
  have he := (univar_series f).eq_formalMultilinearSeries_of_eventually (univar_series g) h
  exact Subtype.ext (PowerSeries.ext fun n ↦ congrFun (ofScalars_series_injective (𝕜 := ℂ) (E := ℂ) he) n)

private lemma univar_unit {f : convergent Unit} (hf : univarCoeff f 0 ≠ 0) : IsUnit f := by
  have hev : evalUnivar f 0 ≠ 0 := by simpa [evalUnivar, ofScalarsSum_zero] using hf
  obtain ⟨g, hg⟩ := univar_of_analytic ((univar_series f).analyticAt.inv hev)
  have hnonzero : ∀ᶠ z in 𝓝 (0 : ℂ), evalUnivar f z ≠ 0 :=
    (univar_series f).analyticAt.continuousAt (compl_singleton_mem_nhds_iff.mpr hev)
  refine isUnit_iff_exists_inv.mpr ⟨g, eval_inj ?_⟩
  filter_upwards [eval_mul f g, hg, hnonzero] with z h1 h2 h3
  have hevalOne : evalUnivar 1 z = 1 := by
    simp [evalUnivar, ofScalars_sum_eq, univarCoeff, PowerSeries.coeff_one, tsum_ite_eq]
  rw [h1, h2, Pi.inv_apply, mul_inv_cancel₀ h3, hevalOne]

private def parameter : convergent Unit := polyToConv Unit (MvPolynomial.X ())

private lemma parameter_val : (parameter : PowerSeries ℂ) = PowerSeries.X := by
  change ((MvPolynomial.X () : MvPolynomial Unit ℂ) : MvPowerSeries Unit ℂ) = _
  rw [MvPolynomial.coe_X]
  rfl

private lemma order_eq_unit_mul {f : convergent Unit} (hf : f ≠ 0) :
    ∃ (n : ℕ) (u : convergent Unit), IsUnit u ∧
      PowerSeries.order (f : PowerSeries ℂ) = n ∧ f = u * parameter ^ n := by
  have hf' : (f : PowerSeries ℂ) ≠ 0 := fun h ↦ hf (Subtype.ext h)
  have hn : ((PowerSeries.order (f : PowerSeries ℂ)).toNat : ENat) = PowerSeries.order (f : PowerSeries ℂ) :=
    PowerSeries.coe_toNat_order hf'
  obtain ⟨hu0, hu1⟩ := PowerSeries.order_eq_nat.mp hn.symm
  obtain ⟨u, hu⟩ := conv_factor_univar hu1
  refine ⟨_, u, univar_unit ?_, hn.symm, Subtype.ext ?_⟩
  · rw [show univarCoeff u 0 = PowerSeries.coeff 0 (u : PowerSeries ℂ) from rfl]
    rw [← PowerSeries.coeff_mul_X_pow _ _ 0, zero_add, ← hu]
    exact hu0
  · simpa only [Subalgebra.coe_mul, Subalgebra.coe_pow, parameter_val] using hu

private lemma univar_dvd_of_order_le (f h : convergent Unit) (hf : f ≠ 0)
    (ho : PowerSeries.order (f : PowerSeries ℂ) ≤ PowerSeries.order (h : PowerSeries ℂ)) : f ∣ h := by
  obtain ⟨n, u, hu, hn, rfl⟩ := order_eq_unit_mul hf
  rw [hn] at ho
  obtain ⟨q, hq⟩ := conv_factor_univar fun m hm ↦
    PowerSeries.coeff_of_lt_order _ ((ENat.natCast_lt_natCast.mpr hm).trans_le ho)
  apply (hu.mul_left_dvd).mpr
  exact ⟨q, Subtype.ext (by simpa only [Subalgebra.coe_mul, Subalgebra.coe_pow, parameter_val, mul_comm] using hq)⟩

private lemma origin_eq_vars : origin = MvPolynomial.idealOfVars _ _ := by
  rw [← pow_one (MvPolynomial.idealOfVars (Fin 2) ℂ)]
  ext a
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  change MvPolynomial.constantCoeff a = 0 ↔ _
  rw [MvPolynomial.constantCoeff_eq]
  constructor
  · intro h m hm
    have hz : m = 0 := by
      apply (Finsupp.degree_eq_zero_iff m).mp
      omega
    simpa only [hz] using h
  · intro h
    exact h 0 (by simp)

private def analyticEq (f g : PlanePoly) : Ideal PlaneAnalytic :=
  Ideal.span {polyToConv _ f, polyToConv _ g}

private abbrev AnQuot (f g : PlanePoly) := PlaneAnalytic ⧸ analyticEq f g


private def extendToLocal {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : PlanePoly →ₐ[ℂ] S) (h : ∀ s : origin.primeCompl, IsUnit (f s)) :
    PlaneLocal →ₐ[ℂ] S where
  __ := IsLocalization.lift (S := PlaneLocal) (g := f.toRingHom) h
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply ℂ PlanePoly PlaneLocal]
    exact (IsLocalization.lift_eq h (algebraMap ℂ PlanePoly c)).trans (f.commutes c)

private lemma extendToLocal_apply {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : PlanePoly →ₐ[ℂ] S) (h : ∀ s : origin.primeCompl, IsUnit (f s)) (p : PlanePoly) :
    extendToLocal f h (algebraMap PlanePoly PlaneLocal p) = f p :=
  IsLocalization.lift_eq (g := f.toRingHom) h p

private lemma localAlgHom_ext {S : Type*} [CommRing S] [Algebra ℂ S]
    (a b : PlaneLocal →ₐ[ℂ] S)
    (h : ∀ p : PlanePoly, a (algebraMap PlanePoly PlaneLocal p) = b (algebraMap PlanePoly PlaneLocal p)) :
    a = b := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext origin.primeCompl
  exact RingHom.ext h

private lemma alg_max_pow {f g : PlanePoly} (h : Module.length PlaneLocal (AlgQuot f g) ≠ ⊤) :
    ∃ N : ℕ, IsLocalRing.maximalIdeal PlaneLocal ^ N ≤ localEq f g := by
  have hlen' : IsFiniteLength (AlgQuot f g) (AlgQuot f g) :=
    Module.length_ne_top_iff.mp ((Module.length_eq_of_surjective
      (S := PlaneLocal) (R := AlgQuot f g) (M := AlgQuot f g) Ideal.Quotient.mk_surjective) ▸ h)
  let _ : IsArtinianRing (AlgQuot f g) := (isFiniteLength_iff_isNoetherian_isArtinian.mp hlen').2
  exact IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _

private def polyToAlgQuot (f g : PlanePoly) : PlanePoly →ₐ[ℂ] AlgQuot f g :=
  (Ideal.Quotient.mkₐ ℂ (localEq f g)).comp (IsScalarTower.toAlgHom ℂ PlanePoly PlaneLocal)

private lemma polyToAlgQuot_f (f g : PlanePoly) : polyToAlgQuot f g f = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert ..))

private lemma polyToAlgQuot_g (f g : PlanePoly) : polyToAlgQuot f g g = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private lemma algTrunc (f g : PlanePoly) {N : ℕ}
    (hN : IsLocalRing.maximalIdeal PlaneLocal ^ N ≤ localEq f g) :
    (MvPolynomial.idealOfVars (Fin 2) ℂ ^ N) ≤ RingHom.ker (polyToAlgQuot f g).toRingHom := by
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply hN
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal origin, ← Ideal.map_pow]
  apply Ideal.mem_map_of_mem
  rwa [origin_eq_vars]

private def liftAlgQuot (f g : PlanePoly) {N : ℕ}
    (hN : IsLocalRing.maximalIdeal PlaneLocal ^ N ≤ localEq f g) :
    MvPowerSeries (Fin 2) ℂ →ₐ[ℂ] AlgQuot f g :=
  (Ideal.Quotient.liftₐ (MvPolynomial.idealOfVars (Fin 2) ℂ ^ N) (polyToAlgQuot f g)
    (fun _ h ↦ algTrunc _ _ hN h)).comp
      ((MvPowerSeries.truncTotalAlgHom (Fin 2) ℂ N).restrictScalars ℂ)

private lemma liftAlgQuot_apply (f g p : PlanePoly) {N : ℕ}
    (hN : IsLocalRing.maximalIdeal PlaneLocal ^ N ≤ localEq f g) :
    liftAlgQuot f g hN (p : MvPowerSeries (Fin 2) ℂ) = polyToAlgQuot f g p := by
  change Ideal.Quotient.liftₐ _ (polyToAlgQuot f g) (fun _ h ↦ algTrunc _ _ hN h) ((MvPowerSeries.truncTotalAlgHom (Fin 2) ℂ N)
    (algebraMap PlanePoly (MvPowerSeries (Fin 2) ℂ) p)) = _
  rw [AlgHom.commutes]
  rfl

private lemma pullback_equation_eq_zero {f : PlanePoly} {n : ℕ} (ν : Normalization f n) :
    ν.pullback (polyToConv _ f) = 0 := by
  apply (RingHom.mem_ker (f := ν.pullback.toRingHom)).mp
  rw [ν.kernel]
  exact Ideal.subset_span rfl

private lemma branch_coe {f : PlanePoly} {n : ℕ} (ν : Normalization f n) (i : Fin n)
    (p : PlanePoly) : (ν.pullback (polyToConv _ p) i).val =
      MvPolynomial.aeval (branchCoordinates ν.pullback i) p := by
  rw [ν.substitution]
  exact MvPowerSeries.subst_coe p

private lemma branch_not_zero {f g : PlanePoly} {n : ℕ} (ν : Normalization f n)
    {N : ℕ} (hN : IsLocalRing.maximalIdeal PlaneLocal ^ N ≤ localEq f g) (i : Fin n) :
    ν.pullback (polyToConv _ g) i ≠ 0 := by
  intro hg
  obtain ⟨j, hj⟩ := ν.nonconstant i
  have hx : MvPolynomial.X j ^ N ∈ MvPolynomial.idealOfVars (Fin 2) ℂ ^ N :=
    Ideal.pow_mem_pow (I := MvPolynomial.idealOfVars (Fin 2) ℂ)
      (Ideal.subset_span (Set.mem_range_self j)) N
  have hloc : algebraMap PlanePoly PlaneLocal (MvPolynomial.X j ^ N) ∈ localEq f g := by
    apply hN
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal origin, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (by rwa [origin_eq_vars])
  have heq : localEq f g = (Ideal.span {f, g}).map (algebraMap PlanePoly PlaneLocal) := by
    simp [localEq, Ideal.map_span, Set.image_insert_eq]
  rw [heq, IsLocalization.algebraMap_mem_map_algebraMap_iff origin.primeCompl] at hloc
  obtain ⟨s, hs, hmes⟩ := hloc
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmes
  let ev : PlanePoly →ₐ[ℂ] PowerSeries ℂ := MvPolynomial.aeval (branchCoordinates ν.pullback i)
  have hsf : ev f = 0 := by rw [← branch_coe ν i f, pullback_equation_eq_zero]; rfl
  have hsg : ev g = 0 := by rw [← branch_coe ν i g, hg]; rfl
  have hsx : ev s ≠ 0 := by
    intro hz
    have hconst : PowerSeries.constantCoeff (ev s) = MvPolynomial.constantCoeff s := by
      change (PowerSeries.constantCoeff.comp ev.toRingHom) s = _
      rw [show PowerSeries.constantCoeff.comp ev.toRingHom =
          MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun _ ↦ (0 : ℂ)) from by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp [ev]
        · intro k
          simpa [ev] using ν.at_origin i k]
      simp [MvPolynomial.eval₂Hom_zero']
    rw [hz, map_zero] at hconst
    exact hs hconst.symm
  have hcontr := congrArg ev hab
  simp only [map_mul, map_add, map_pow, hsf, hsg, mul_zero, add_zero, ev,
    MvPolynomial.aeval_X] at hcontr
  exact (mul_ne_zero hsx (pow_ne_zero _ hj)) hcontr.symm

private lemma powerSeries_order_subst {f : PlanePoly} {n : ℕ} (ν : Normalization f n)
    (a : PlaneAnalytic) (i : Fin n) :
    MvPowerSeries.order a.val ≤ PowerSeries.order ((ν.pullback a i).val : PowerSeries ℂ) := by
  have hzero : ∀ j, MvPowerSeries.constantCoeff (branchCoordinates ν.pullback i j) = 0 :=
    ν.at_origin i
  rw [PowerSeries.order_eq_order, ν.substitution]
  have hmin : 1 ≤ ⨅ j, MvPowerSeries.order (branchCoordinates ν.pullback i j) :=
    le_iInf fun j ↦ MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hzero j)
  calc
    MvPowerSeries.order a.val ≤ (⨅ j, MvPowerSeries.order (branchCoordinates ν.pullback i j)) *
        MvPowerSeries.order a.val := by
      simpa only [mul_one, one_mul, mul_comm] using mul_le_mul_right hmin (MvPowerSeries.order a.val)
    _ ≤ _ := MvPowerSeries.le_order_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hzero) _

-- Multiplication by the conductor element carries every disk germ back into the curve ring.
-- A large enough order on every disk then implies membership in the analytic intersection ideal.
private lemma high_order_mem {f g : PlanePoly} {n : ℕ} (ν : Normalization f n)
    (hg : ∀ i, ν.pullback (polyToConv _ g) i ≠ 0) :
    ∃ N : ℕ, ∀ a : PlaneAnalytic, (N : ENat) ≤ MvPowerSeries.order a.val →
      a ∈ analyticEq f g := by
  classical
  obtain ⟨d, hd, hcond⟩ := ν.conductor
  let p : Discs n := ν.pullback d * ν.pullback (polyToConv _ g)
  have hp (i : Fin n) : p i ≠ 0 := mul_ne_zero (hd i) (hg i)
  let orders (i : Fin n) := (PowerSeries.order ((p i).val : PowerSeries ℂ)).toNat
  let N := Finset.univ.sup orders
  refine ⟨N, fun a ha ↦ ?_⟩
  have hdiv (i : Fin n) : p i ∣ ν.pullback a i := by
    refine univar_dvd_of_order_le _ _ (hp i) ?_
    have hord : (orders i : ENat) = PowerSeries.order ((p i).val : PowerSeries ℂ) :=
      PowerSeries.coe_toNat_order (fun h ↦ hp i (Subtype.ext h))
    rw [← hord]
    exact (ENat.natCast_le_natCast.mpr (Finset.le_sup (f := orders) (Finset.mem_univ i))).trans
      (ha.trans (powerSeries_order_subst ν a i))
  choose b hb using hdiv
  obtain ⟨q, hq⟩ := hcond b
  have heq : ν.pullback (a - q * polyToConv _ g) = 0 := by
    ext i : 1
    simp only [map_sub, map_mul, Pi.sub_apply, Pi.mul_apply, Pi.zero_apply]
    rw [congrFun hq i, hb i]
    change p i * b i - (ν.pullback d i * b i) * ν.pullback (polyToConv _ g) i = 0
    dsimp [p]
    ring
  have hin : a - q * polyToConv _ g ∈ Ideal.span {polyToConv _ f} := by
    rw [← ν.kernel]
    exact heq
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hin
  apply Ideal.mem_span_pair.mpr
  refine ⟨c, q, ?_⟩
  linear_combination -hc

private def polyToAnQuot (f g : PlanePoly) : PlanePoly →ₐ[ℂ] AnQuot f g :=
  (Ideal.Quotient.mkₐ ℂ (analyticEq f g)).comp (polyToConv _)

private lemma polyToAnQuot_surj {f g : PlanePoly} {N : ℕ}
    (hN : ∀ a : PlaneAnalytic, (N : ENat) ≤ MvPowerSeries.order a.val → a ∈ analyticEq f g) :
    Function.Surjective (polyToAnQuot f g) := by
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  let p := MvPowerSeries.truncTotal N a.val
  refine ⟨p, Ideal.Quotient.eq.mpr ?_⟩
  apply hN
  apply MvPowerSeries.nat_le_order
  intro k hk
  change MvPowerSeries.coeff k ((p : MvPowerSeries (Fin 2) ℂ) - a.val) = 0
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hk, sub_self]

private lemma polyToAnQuot_unit {f g : PlanePoly} {N : ℕ}
    (hN : ∀ a : PlaneAnalytic, (N : ENat) ≤ MvPowerSeries.order a.val → a ∈ analyticEq f g)
    (s : origin.primeCompl) : IsUnit (polyToAnQuot f g s) := by
  let c := MvPolynomial.constantCoeff (s : PlanePoly)
  let z : PlaneAnalytic := polyToConv _ ((s : PlanePoly) - MvPolynomial.C c)
  have hzero : MvPowerSeries.constantCoeff z.val = 0 := by
    change MvPowerSeries.constantCoeff
      ((((s : PlanePoly) - MvPolynomial.C c : PlanePoly) : MvPowerSeries (Fin 2) ℂ)) = 0
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, map_sub, MvPolynomial.constantCoeff_C, sub_self]
  have hnil : IsNilpotent (polyToAnQuot f g ((s : PlanePoly) - MvPolynomial.C c)) := by
    refine ⟨N, ?_⟩
    change (Ideal.Quotient.mk (analyticEq f g) z) ^ N = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (hN (z ^ N) (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero N hzero))
  have hc : c ≠ 0 := s.prop
  have hunit : IsUnit (polyToAnQuot f g (MvPolynomial.C c)) := by
    have hc' := (isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ (AnQuot f g))
    rw [← (polyToAnQuot f g).commutes] at hc'
    exact hc'
  rw [← sub_add_cancel (s : PlanePoly) (MvPolynomial.C c), map_add]
  exact hnil.isUnit_add_right_of_commute hunit (Commute.all (S := AnQuot f g) _ _)

private def algebraicToAnalytic (f g : PlanePoly) {M : ℕ}
    (hM : ∀ a : PlaneAnalytic, (M : ENat) ≤ MvPowerSeries.order a.val → a ∈ analyticEq f g) :
    AlgQuot f g →ₐ[ℂ] AnQuot f g := by
  let a : PlaneLocal →ₐ[ℂ] AnQuot f g :=
    extendToLocal (S := AnQuot f g) (polyToAnQuot f g) (polyToAnQuot_unit hM)
  refine Ideal.Quotient.liftₐ _ a ?_
  intro x hx
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hx
  have hf : a (algebraMap PlanePoly PlaneLocal f) = 0 := by
    rw [extendToLocal_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert ..))
  have hg : a (algebraMap PlanePoly PlaneLocal g) = 0 := by
    rw [extendToLocal_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  simp [hf, hg]

private lemma algebraicToAnalytic_on_poly (f g p : PlanePoly) {M : ℕ}
    (hM : ∀ a : PlaneAnalytic, (M : ENat) ≤ MvPowerSeries.order a.val → a ∈ analyticEq f g) :
    algebraicToAnalytic f g hM (polyToAlgQuot f g p) = polyToAnQuot f g p := by
  exact extendToLocal_apply (S := AnQuot f g) (polyToAnQuot f g) (polyToAnQuot_unit hM) p

private def analyticToAlgebraic (f g : PlanePoly) {N : ℕ}
    (hN : IsLocalRing.maximalIdeal PlaneLocal ^ N ≤ localEq f g) :
    AnQuot f g →ₐ[ℂ] AlgQuot f g := by
  let a := (liftAlgQuot f g hN).comp (convergent (Fin 2)).val
  refine Ideal.Quotient.liftₐ _ a ?_
  intro x hx
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.mp hx
  have hf : a (polyToConv _ f) = 0 :=
    (liftAlgQuot_apply f g f hN).trans (polyToAlgQuot_f f g)
  have hg : a (polyToConv _ g) = 0 :=
    (liftAlgQuot_apply f g g hN).trans (polyToAlgQuot_g f g)
  simp [hf, hg]

private lemma analyticToAlgebraic_on_poly (f g p : PlanePoly) {N : ℕ}
    (hN : IsLocalRing.maximalIdeal PlaneLocal ^ N ≤ localEq f g) :
    analyticToAlgebraic f g hN (polyToAnQuot f g p) = polyToAlgQuot f g p :=
  liftAlgQuot_apply f g p hN

-- Both maps agree with the quotient maps on polynomials. Truncation supplies polynomial
-- representatives on the analytic side. The localization property checks the inverse.
private lemma compare_local_quotients {f g : PlanePoly} {N M : ℕ}
    (hN : IsLocalRing.maximalIdeal PlaneLocal ^ N ≤ localEq f g)
    (hM : ∀ a : PlaneAnalytic, (M : ENat) ≤ MvPowerSeries.order a.val → a ∈ analyticEq f g) :
    Module.length ℂ (AlgQuot f g) = Module.length ℂ (AnQuot f g) := by
  let a := algebraicToAnalytic f g hM
  let b := analyticToAlgebraic f g hN
  have hs : Function.Surjective a := fun y ↦ by
    obtain ⟨p, rfl⟩ := polyToAnQuot_surj hM y
    exact ⟨polyToAlgQuot f g p, algebraicToAnalytic_on_poly f g p hM⟩
  have hcomp : b.comp a = AlgHom.id ℂ (AlgQuot f g) := by
    apply AlgHom.ext
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hcomp' :
        (b.comp a).comp (Ideal.Quotient.mkₐ ℂ (localEq f g)) =
          Ideal.Quotient.mkₐ ℂ (localEq f g) := by
      apply localAlgHom_ext (S := AlgQuot f g)
      intro p
      change b (a (polyToAlgQuot f g p)) = polyToAlgQuot f g p
      rw [algebraicToAnalytic_on_poly, analyticToAlgebraic_on_poly]
    exact DFunLike.congr_fun hcomp' x
  have hi : Function.Injective a := by
    intro x y h
    have h' := congrArg b h
    change (b.comp a) x = (b.comp a) y at h'
    simpa only [hcomp, AlgHom.id_apply] using h'
  exact (AlgEquiv.ofBijective a ⟨hi, hs⟩).toLinearEquiv.length_eq

private def univarJet (m : ℕ) : convergent Unit →ₗ[ℂ] Fin m → ℂ :=
  LinearMap.pi fun i ↦ (PowerSeries.coeff (R := ℂ) i).comp (convergent Unit).val.toLinearMap

private lemma univarJet_surj (m : ℕ) : Function.Surjective (univarJet m) := by
  classical
  intro x
  refine ⟨∑ j : Fin m, x j • parameter ^ (j : ℕ), ?_⟩
  funext i
  change PowerSeries.coeff (i : ℕ) ((convergent Unit).val (∑ j : Fin m, x j • parameter ^ (j : ℕ))) = _
  simp only [map_sum, map_pow, map_smul]
  have hcoeff (j : Fin m) :
      PowerSeries.coeff (i : ℕ) ((parameter : PowerSeries ℂ) ^ (j : ℕ)) =
        if (i : ℕ) = (j : ℕ) then 1 else 0 := by
    rw [parameter_val, PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · change x i • PowerSeries.coeff (i : ℕ) ((parameter : PowerSeries ℂ) ^ (i : ℕ)) = _
    rw [hcoeff]
    simp
  · intro j _ hj
    have hj' : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
    change x j • PowerSeries.coeff (i : ℕ) ((parameter : PowerSeries ℂ) ^ (j : ℕ)) = 0
    rw [hcoeff]
    simp [hj']
  · simp

private def discsJet {n : ℕ} (m : Fin n → ℕ) :
    Discs n →ₗ[ℂ] ((i : Fin n) → Fin (m i) → ℂ) :=
  LinearMap.pi fun i ↦ (univarJet (m i)).comp (LinearMap.proj i)

private lemma discsJet_surj {n : ℕ} (m : Fin n → ℕ) : Function.Surjective (discsJet m) := by
  intro b
  choose a ha using fun i ↦ univarJet_surj (m i) (b i)
  exact ⟨a, funext ha⟩

private def multRange {B : Type*} [CommRing B] [Algebra ℂ B] (g : B) : Submodule ℂ B :=
  (LinearMap.mul ℂ B g).range

private lemma discs_colength {n : ℕ} (g : Discs n) (hg : ∀ i, g i ≠ 0) :
    Module.length ℂ (Discs n ⧸ multRange g) =
      ∑ i, PowerSeries.order ((g i).val : PowerSeries ℂ) := by
  classical
  let m : Fin n → ℕ := fun i ↦ (PowerSeries.order ((g i).val : PowerSeries ℂ)).toNat
  have hm (i : Fin n) : (m i : ENat) = PowerSeries.order ((g i).val : PowerSeries ℂ) :=
    PowerSeries.coe_toNat_order fun h ↦ hg i (Subtype.ext h)
  have hker : (discsJet m).ker = multRange g := by
    ext a
    constructor
    · intro ha
      have hd (i : Fin n) : g i ∣ a i := by
        apply univar_dvd_of_order_le _ _ (hg i)
        rw [← hm i]
        apply PowerSeries.nat_le_order
        intro j hj
        exact congrFun (congrFun (LinearMap.mem_ker.mp ha) i) ⟨j, hj⟩
      choose b hb using hd
      exact ⟨b, funext fun i ↦ (hb i).symm⟩
    · rintro ⟨b, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i j
      change PowerSeries.coeff (j : ℕ) (((g i).val : PowerSeries ℂ) * (b i).val) = 0
      apply PowerSeries.coeff_of_lt_order
      apply (ENat.natCast_lt_natCast.mpr j.isLt).trans_le
      rw [hm, PowerSeries.order_mul]
      exact le_self_add
  rw [← hker, ((discsJet m).quotKerEquivOfSurjective (discsJet_surj m)).length_eq,
    Module.length_pi_of_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hm i]
  simp [Module.length_eq_finrank]

private lemma length_quotient_chain {V : Type*} [AddCommGroup V] [Module ℂ V]
    {p q : Submodule ℂ V} (hpq : p ≤ q) :
    Module.length ℂ (V ⧸ p) =
      Module.length ℂ (q ⧸ p.comap q.subtype) + Module.length ℂ (V ⧸ q) := by
  let u : (q ⧸ p.comap q.subtype) →ₗ[ℂ] (V ⧸ p) :=
    Submodule.mapQ _ _ q.subtype le_rfl
  let v : (V ⧸ p) →ₗ[ℂ] (V ⧸ q) := Submodule.factor hpq
  refine Module.length_eq_add_of_exact u v ?_ (Submodule.factor_surjective hpq) ?_
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := (p.comap q.subtype).mkQ_surjective a
    change (p.mkQ x.val) = 0 at ha
    exact (Submodule.Quotient.mk_eq_zero (p.comap q.subtype)).mpr
      ((Submodule.Quotient.mk_eq_zero p).mp ha)
  · intro a
    obtain ⟨x, rfl⟩ := p.mkQ_surjective a
    constructor
    · intro hx
      have hq : x ∈ q := (Submodule.Quotient.mk_eq_zero _).mp hx
      exact ⟨(p.comap q.subtype).mkQ ⟨x, hq⟩, rfl⟩
    · rintro ⟨b, hb⟩
      obtain ⟨y, rfl⟩ := (p.comap q.subtype).mkQ_surjective b
      change p.mkQ y.val = p.mkQ x at hb
      rw [← hb]
      exact (Submodule.Quotient.mk_eq_zero _).mpr y.prop

private lemma length_range_quotient {V : Type*} [AddCommGroup V] [Module ℂ V]
    (μ : V →ₗ[ℂ] V) (hμ : Function.Injective μ) (T : Submodule ℂ V) :
    Module.length ℂ (V ⧸ T) =
      Module.length ℂ (μ.range ⧸ (T.map μ).comap μ.range.subtype) := by
  let e : V ≃ₗ[ℂ] μ.range := LinearEquiv.ofBijective μ.rangeRestrict
    ⟨fun _ _ h ↦ hμ (congrArg Subtype.val h), μ.surjective_rangeRestrict⟩
  have he : T.map e.toLinearMap = (T.map μ).comap μ.range.subtype := by
    ext x
    change (∃ y ∈ T, e y = x) ↔ ∃ y ∈ T, μ y = x.val
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, congrArg Subtype.val hyx⟩,
      fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, Subtype.ext hyx⟩⟩
  exact (Submodule.Quotient.equiv T _ e he).length_eq

private lemma length_quotient_source_range {A B : Type*} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (φ : A →ₗ[ℂ] B) (P : Submodule ℂ B) (I : Submodule ℂ A)
    (h : ∀ x, φ x ∈ P ↔ x ∈ I) :
    Module.length ℂ (A ⧸ I) =
      Module.length ℂ (φ.range ⧸ P.comap φ.range.subtype) := by
  let J := P.comap φ.range.subtype
  let w : A →ₗ[ℂ] (φ.range ⧸ J) := J.mkQ.comp φ.rangeRestrict
  have hw : Function.Surjective w :=
    (Submodule.mkQ_surjective J).comp φ.surjective_rangeRestrict
  have hk : w.ker = I := by
    ext x
    change (Submodule.Quotient.mk (p := J) (φ.rangeRestrict x)) = 0 ↔ x ∈ I
    rw [Submodule.Quotient.mk_eq_zero]
    exact h x
  rw [← hk]
  exact (w.quotKerEquivOfSurjective hw).length_eq

-- In the product B of disk rings, T is the curve ring, P is gT and G is gB.
-- Multiplication by g identifies B/T with G/P, so the two quotient chains cancel B/T.
set_option maxHeartbeats 300000 in
private lemma normalization_colength {f g : PlanePoly} {n : ℕ} (ν : Normalization f n)
    (hg : ∀ i, ν.pullback (polyToConv _ g) i ≠ 0) :
    Module.length ℂ (AnQuot f g) =
      ∑ i, PowerSeries.order ((ν.pullback (polyToConv _ g) i).val : PowerSeries ℂ) := by
  classical
  let φ : PlaneAnalytic →ₗ[ℂ] Discs n := ν.pullback.toLinearMap
  let gA : PlaneAnalytic := polyToConv _ g
  let gB : Discs n := φ gA
  let μ : (Discs n) →ₗ[ℂ] Discs n := LinearMap.mul ℂ (Discs n) gB
  let T : Submodule ℂ (Discs n) := φ.range
  let P : Submodule ℂ (Discs n) := T.map μ
  let G : Submodule ℂ (Discs n) := μ.range
  have hPT : P ≤ T := by
    rintro b ⟨c, ⟨x, rfl⟩, rfl⟩
    exact ⟨gA * x, map_mul ν.pullback gA x⟩
  have hPG : P ≤ G := fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  have hT : Module.length ℂ ((Discs n) ⧸ T) ≠ ⊤ := by
    obtain ⟨d, hd, hcon⟩ := ν.conductor
    have hD : multRange (ν.pullback d) ≤ T := fun _ ⟨b, hb⟩ ↦ by
      obtain ⟨a, ha⟩ := hcon b
      exact ⟨a, ha.trans hb⟩
    have hle := Module.length_le_of_surjective (Submodule.factor hD)
      (Submodule.factor_surjective hD)
    rw [discs_colength _ hd] at hle
    have hs : (∑ i, PowerSeries.order ((ν.pullback d i).val : PowerSeries ℂ)) ≠ ⊤ :=
      (ENat.sum_ne_top).mpr fun i _ ↦ PowerSeries.order_finite_iff_ne_zero.mpr
        (fun h ↦ hd i (Subtype.ext h)) |>.ne
    exact ((lt_top_iff_ne_top.mpr hs).trans_le' hle).ne
  have hμ : Function.Injective μ := by
    intro a b hab
    funext i
    exact mul_left_cancel₀ (hg i) (congrFun hab i)
  have hGeq := length_range_quotient μ hμ T
  have hmem (x : PlaneAnalytic) : φ x ∈ P ↔ x ∈ analyticEq f g := by
    change (∃ y ∈ T, μ y = φ x) ↔ x ∈ analyticEq f g
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, hy⟩
      have hy' : ν.pullback (x - gA * y) = 0 := by
        rw [map_sub, map_mul, sub_eq_zero]
        exact hy.symm
      have hx : x - gA * y ∈ Ideal.span {polyToConv _ f} := by
        rw [← ν.kernel]
        exact hy'
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx
      apply Ideal.mem_span_pair.mpr
      refine ⟨c, y, ?_⟩
      change c * polyToConv _ f + y * gA = x
      linear_combination -hc
    · intro hx
      obtain ⟨c, y, rfl⟩ := Ideal.mem_span_pair.mp hx
      refine ⟨φ y, ⟨y, rfl⟩, ?_⟩
      change ν.pullback gA * ν.pullback y =
        ν.pullback (c * polyToConv _ f + y * gA)
      rw [map_add, map_mul, map_mul, pullback_equation_eq_zero, mul_zero, zero_add, mul_comm]
  have hWeq := length_quotient_source_range φ P ((analyticEq f g).restrictScalars ℂ) hmem
  have h1 := length_quotient_chain hPT
  have h2 := length_quotient_chain hPG
  rw [← hGeq, add_comm] at h2
  have hcol := WithTop.add_right_cancel hT (h1.symm.trans h2)
  exact hWeq.trans (hcol.trans (discs_colength gB hg))

private lemma residue_C_surj :
    Function.Surjective (algebraMap ℂ (IsLocalRing.ResidueField PlaneLocal)) := by
  have hs := origin.algebraMap_residueField_surjective
  intro x
  obtain ⟨p, rfl⟩ := hs x
  refine ⟨MvPolynomial.constantCoeff p, ?_⟩
  change algebraMap ℂ origin.ResidueField (MvPolynomial.constantCoeff p) = _
  rw [IsScalarTower.algebraMap_apply ℂ PlanePoly origin.ResidueField, ← sub_eq_zero, ← map_sub]
  apply Ideal.algebraMap_residueField_eq_zero.mpr
  change MvPolynomial.constantCoeff (MvPolynomial.C (MvPolynomial.constantCoeff p) - p) = 0
  simp

private lemma local_length_complex (f g : PlanePoly) :
    Module.length PlaneLocal (AlgQuot f g) = Module.length ℂ (AlgQuot f g) := by
  have hres : Function.Surjective
      (algebraMap (IsLocalRing.ResidueField ℂ) (IsLocalRing.ResidueField PlaneLocal)) := by
    intro x
    obtain ⟨c, hc⟩ := residue_C_surj x
    exact ⟨IsLocalRing.residue ℂ c, hc⟩
  rw [IsLocalRing.length_restrictScalars ℂ PlaneLocal (AlgQuot f g),
    Module.length_eq_of_surjective (M := IsLocalRing.ResidueField PlaneLocal) hres]
  simp

private lemma eval_one (z : ℂ) : evalUnivar 1 z = 1 := by
  simp [evalUnivar, ofScalars_sum_eq, univarCoeff, PowerSeries.coeff_one, tsum_ite_eq]

private lemma eval_parameter (z : ℂ) : evalUnivar parameter z = z := by
  simp [evalUnivar, ofScalars_sum_eq, univarCoeff, parameter_val, PowerSeries.coeff_X,
    tsum_ite_eq]

private lemma eval_parameter_pow (m : ℕ) :
    evalUnivar (parameter ^ m) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z ^ m := by
  induction m with
  | zero =>
      filter_upwards [] with z
      simp [eval_one]
  | succ m ih =>
      rw [pow_succ]
      filter_upwards [eval_mul (parameter ^ m) parameter, ih] with z he h
      rw [he, h, eval_parameter, pow_succ]

private lemma analytic_order_of_series (f : convergent Unit) (hf : f ≠ 0) :
    analyticOrderAt (evalUnivar f) 0 = PowerSeries.order (f : PowerSeries ℂ) := by
  obtain ⟨m, u, hu, hm, hfact⟩ := order_eq_unit_mul hf
  rw [hm]
  apply (univar_series f).analyticAt.analyticOrderAt_eq_natCast.mpr
  refine ⟨evalUnivar u, (univar_series u).analyticAt, ?_, ?_⟩
  · rw [evalUnivar, ofScalarsSum_zero, smul_eq_mul, mul_one]
    rw [univarCoeff, PowerSeries.coeff_zero_eq_constantCoeff]
    exact (PowerSeries.isUnit_iff_constantCoeff.mp
      (hu.map (convergent Unit).val.toMonoidHom)).ne_zero
  · rw [hfact]
    filter_upwards [eval_mul u (parameter ^ m), eval_parameter_pow m] with z h₁ h₂
    rw [h₁, h₂, sub_zero, smul_eq_mul, mul_comm]

end OMA.S_mo_361856

open OMA.S_mo_361856 in
theorem OMA.solution : type_of% @OMA.S_mo_361856.main := by
  classical
  intro p f g n _ _ _ ν hfin
  obtain ⟨N, hN⟩ := alg_max_pow hfin
  have hg := branch_not_zero ν hN
  obtain ⟨M, hM⟩ := high_order_mem ν hg
  rw [local_length_complex, compare_local_quotients hN hM, normalization_colength ν hg]
  apply Finset.sum_congr rfl
  intro i _
  exact (analytic_order_of_series _ (hg i)).symm

end
