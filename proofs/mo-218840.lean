import OMAStatements.S_mo_218840

namespace OMA.S_mo_218840

open MeasureTheory Filter Topology
open scoped FourierTransform Pointwise

@[simp] lemma norm_fourierChar_coe (t : ℝ) : ‖(Real.fourierChar t : ℂ)‖ = 1 := by
  rw [Real.fourierChar_apply, Complex.norm_exp_ofReal_mul_I]

/-! ### Section 1: Domain geometry and affine dilations -/

lemma finrank_plane : Module.finrank ℝ Plane = 2 := by
  rw [finrank_euclideanSpace_fin]

lemma domain_basic {Ω : Set Plane} (hΩ : IsBoundedConvexPolygonalDomain Ω) :
    IsOpen Ω ∧ Convex ℝ Ω ∧ IsCompact (closure Ω) ∧ volume Ω < ⊤ ∧ Ω.Nonempty := by
  rcases hΩ with ⟨P, rfl, hne⟩
  have hconv : Convex ℝ (interior (convexHull ℝ (P : Set Plane))) :=
    (convex_convexHull ℝ (P : Set Plane)).interior
  have hcompK : IsCompact (convexHull ℝ (P : Set Plane)) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) P.finite_toSet
  have hsub : closure (interior (convexHull ℝ (P : Set Plane))) ⊆
      convexHull ℝ (P : Set Plane) :=
    closure_minimal interior_subset hcompK.isClosed
  have hcomp : IsCompact (closure (interior (convexHull ℝ (P : Set Plane)))) :=
    hcompK.of_isClosed_subset isClosed_closure hsub
  have hvol : volume (interior (convexHull ℝ (P : Set Plane))) < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) hcomp.measure_lt_top
  exact ⟨isOpen_interior, hconv, hcomp, hvol, hne⟩

noncomputable def dilate (x₀ : Plane) (lam : ℝ) (x : Plane) : Plane :=
  x₀ + lam • (x - x₀)

lemma dilate_inv (x₀ : Plane) {lam : ℝ} (hlam : lam ≠ 0) (x : Plane) :
    dilate x₀ lam (dilate x₀ lam⁻¹ x) = x := by
  simp [dilate, smul_smul, mul_inv_cancel₀ hlam]

lemma inv_dilate (x₀ : Plane) {lam : ℝ} (hlam : lam ≠ 0) (x : Plane) :
    dilate x₀ lam⁻¹ (dilate x₀ lam x) = x := by
  simp [dilate, smul_smul, inv_mul_cancel₀ hlam]

lemma contDiff_dilate (x₀ : Plane) (lam : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (dilate x₀ lam) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul lam)

lemma closure_thickening_subset_dilate {Ω : Set Plane} (hopen : IsOpen Ω) (hconv : Convex ℝ Ω)
    (hcomp : IsCompact (closure Ω)) {x₀ : Plane} (hx₀ : x₀ ∈ Ω) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ x ∈ closure Ω, ∀ y : Plane, ‖y - x‖ ≤ η₀ → dilate x₀ lam y ∈ Ω := by
  let U : Set Plane := {x | dilate x₀ lam x ∈ Ω}
  have hUopen : IsOpen U := hopen.preimage (contDiff_dilate x₀ lam (n := 0)).continuous
  have hsub : closure Ω ⊆ U := by
    rcases Metric.isOpen_iff.mp hopen x₀ hx₀ with ⟨r₀, hr₀, hball⟩
    intro x hx
    have hrad : 0 < (1 - lam) / lam * r₀ :=
      mul_pos (div_pos (sub_pos.mpr h1) h0) hr₀
    rcases Metric.mem_closure_iff.mp hx _ hrad with ⟨y, hyΩ, hxy⟩
    let z : Plane := x₀ + (lam / (1 - lam)) • (x - y)
    have hz : z ∈ Ω := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (div_nonneg h0.le (sub_pos.mpr h1).le)]
      have hne1 : 1 - lam ≠ 0 := ne_of_gt (sub_pos.mpr h1)
      have hlt : lam / (1 - lam) * ‖x - y‖ < lam / (1 - lam) * ((1 - lam) / lam * r₀) :=
        mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hxy) (div_pos h0 (sub_pos.mpr h1))
      have hsimp : lam / (1 - lam) * ((1 - lam) / lam * r₀) = r₀ := by
        field_simp [h0.ne', hne1]
      rwa [hsimp] at hlt
    have hcomb : (1 - lam) • z + lam • y = dilate x₀ lam x := by
      have hne1 : 1 - lam ≠ 0 := ne_of_gt (sub_pos.mpr h1)
      have hmul : (1 - lam) * (lam / (1 - lam)) = lam := mul_div_cancel₀ lam hne1
      simp only [z, dilate, smul_add, smul_smul, hmul, smul_sub]
      module
    change dilate x₀ lam x ∈ Ω
    rw [← hcomb]
    exact hconv hz hyΩ (sub_pos.mpr h1).le h0.le (sub_add_cancel 1 lam)
  have hpoint : ∀ x : Plane, ∃ r : ℝ, 0 < r ∧ (x ∈ closure Ω → Metric.ball x (2 * r) ⊆ U) := by
    intro x
    by_cases hx : x ∈ closure Ω
    · rcases Metric.isOpen_iff.mp hUopen x (hsub hx) with ⟨r, hr, hbr⟩
      exact ⟨r / 2, half_pos hr,
        fun _ => by simpa [mul_div_cancel₀ r (two_ne_zero' ℝ)] using hbr⟩
    · exact ⟨1, one_pos, fun h => False.elim (hx h)⟩
  choose r hr hbr using hpoint
  rcases hcomp.elim_nhds_subcover (fun x => Metric.ball x (r x))
    (fun x _ => Metric.ball_mem_nhds x (hr x)) with ⟨t, ht, hcov⟩
  by_cases htne : t.Nonempty
  · let η₀ : ℝ := (t.image r).min' (htne.image r) / 2
    have hη₀ : 0 < η₀ := by
      rcases Finset.mem_image.mp ((t.image r).min'_mem (htne.image r)) with ⟨c, _, hc⟩
      dsimp only [η₀]; rw [← hc]; exact half_pos (hr c)
    refine ⟨η₀, hη₀, fun x hx y hy => ?_⟩
    rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨c, hct, hxc⟩
    have hmin : (t.image r).min' (htne.image r) ≤ r c :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem r hct)
    have hrc : 0 < r c := hr c
    apply hbr c (ht c hct)
    rw [Metric.mem_ball, dist_eq_norm] at hxc ⊢
    calc ‖y - c‖ = ‖(y - x) + (x - c)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x - c‖ := norm_add_le _ _
      _ < r c + r c := by dsimp only [η₀] at hy; linarith
      _ = 2 * r c := by ring
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨c, hct, _⟩
    exact False.elim (htne ⟨c, hct⟩)

lemma map_dilate_volume (x₀ : Plane) {lam : ℝ} (hlam : 0 < lam) :
    Measure.map (dilate x₀ lam) (volume : Measure Plane) =
      ENNReal.ofReal (lam⁻¹ ^ 2) • (volume : Measure Plane) := by
  ext s hs
  rw [Measure.map_apply (contDiff_dilate x₀ lam (n := 0)).continuous.measurable hs,
    Measure.smul_apply, smul_eq_mul]
  have hpre : dilate x₀ lam ⁻¹' s = dilate x₀ lam⁻¹ '' s := by
    ext x; constructor
    · intro hx; exact ⟨dilate x₀ lam x, hx, inv_dilate x₀ hlam.ne' x⟩
    · rintro ⟨y, hy, rfl⟩; change dilate x₀ lam (dilate x₀ lam⁻¹ y) ∈ s; rwa [dilate_inv x₀ hlam.ne']
  have himg : dilate x₀ lam⁻¹ '' s = (fun y => (x₀ - lam⁻¹ • x₀) + y) '' (lam⁻¹ • s) := by
    ext x; simp only [Set.mem_image, Set.mem_smul_set, dilate]
    constructor
    · rintro ⟨y, hy, rfl⟩; refine ⟨lam⁻¹ • y, ⟨y, hy, rfl⟩, ?_⟩; rw [smul_sub]; abel
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; refine ⟨y, hy, ?_⟩; rw [smul_sub]; abel
  rw [hpre, himg, Set.image_add_left, measure_preimage_add, Measure.addHaar_smul, finrank_plane,
    abs_of_pos (pow_pos (inv_pos.mpr hlam) 2)]

lemma integral_comp_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ : Plane) {lam : ℝ} (hlam : 0 < lam) (f : Plane → E) :
    ∫ x : Plane, f (dilate x₀ lam x) = (lam⁻¹ ^ 2) • ∫ y : Plane, f y := by
  by_cases hmeas : AEStronglyMeasurable f volume
  · have hmap := map_dilate_volume x₀ hlam
    have hmeas' : AEStronglyMeasurable f (Measure.map (dilate x₀ lam) volume) := by
      rw [hmap]; exact hmeas.smul_measure _
    rw [← integral_map (contDiff_dilate x₀ lam (n := 0)).continuous.aemeasurable hmeas',
      hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  · have hnot : ¬Integrable (fun x => f (dilate x₀ lam x)) volume := fun hfi => hmeas (by
      have hmap := map_dilate_volume x₀ (inv_pos.mpr hlam)
      have hc' : AEStronglyMeasurable (fun x => f (dilate x₀ lam x))
          (Measure.map (dilate x₀ lam⁻¹) volume) := by rw [hmap]; exact hfi.1.smul_measure _
      have hcomp := hc'.comp_aemeasurable
        (contDiff_dilate x₀ lam⁻¹ (n := 0)).continuous.aemeasurable
      have heq : ((fun x => f (dilate x₀ lam x)) ∘ dilate x₀ lam⁻¹) = f := by
        ext y; exact congr_arg f (dilate_inv x₀ hlam.ne' y)
      rwa [heq] at hcomp)
    rw [integral_undef hnot, integral_undef (fun hfi => hmeas hfi.1), smul_zero]

lemma eLpNorm_comp_dilate {E : Type*} [NormedAddCommGroup E]
    (x₀ : Plane) {lam : ℝ} (hlam : 0 < lam) {f : Plane → E}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x => f (dilate x₀ lam x)) 2 volume =
      ENNReal.ofReal lam⁻¹ * eLpNorm f 2 volume := by
  have hmap := map_dilate_volume x₀ hlam
  have hf' : AEStronglyMeasurable f (Measure.map (dilate x₀ lam) volume) := by
    rw [hmap]; exact hf.smul_measure _
  have hcomp : eLpNorm (f ∘ dilate x₀ lam) 2 volume =
      eLpNorm f 2 (Measure.map (dilate x₀ lam) volume) :=
    eLpNorm_comp_measurePreserving hf'
      ⟨(contDiff_dilate x₀ lam (n := 0)).continuous.measurable, rfl⟩
  change eLpNorm (f ∘ dilate x₀ lam) 2 volume = _
  rw [hcomp, hmap, eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul]
  congr 1
  have htwo : (2 : ENNReal)⁻¹.toReal = (1 / 2 : ℝ) := by norm_num
  rw [one_div, htwo, ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.mpr hlam) 2),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (inv_pos.mpr hlam).le]

lemma memLp_comp_dilate {E : Type*} [NormedAddCommGroup E]
    (x₀ : Plane) {lam : ℝ} (hlam : 0 < lam) {f : Plane → E} (hf : MemLp f 2 volume) :
    MemLp (fun x => f (dilate x₀ lam x)) 2 volume := by
  have hmap := map_dilate_volume x₀ hlam
  have hqmp : Measure.QuasiMeasurePreserving (dilate x₀ lam) volume volume :=
    ⟨(contDiff_dilate x₀ lam (n := 0)).continuous.measurable, by
      rw [hmap]; exact Measure.smul_absolutelyContinuous⟩
  refine ⟨hf.1.comp_quasiMeasurePreserving hqmp, ?_⟩
  rw [eLpNorm_comp_dilate x₀ hlam hf.1]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2

lemma integrable_comp_dilate {E : Type*} [NormedAddCommGroup E]
    (x₀ : Plane) {lam : ℝ} (hlam : 0 < lam) {f : Plane → E} (hf : Integrable f volume) :
    Integrable (fun x => f (dilate x₀ lam x)) volume := by
  have hmap := map_dilate_volume x₀ hlam
  have hf' : Integrable f (Measure.map (dilate x₀ lam) volume) := by
    rw [hmap]; exact hf.smul_measure ENNReal.ofReal_ne_top
  exact hf'.comp_measurable (contDiff_dilate x₀ lam (n := 0)).continuous.measurable

/-! ### Section 2: Bessel weights, integration by parts, and Schwartz Parseval -/

lemma eLpNorm_two_eq_ofReal_sqrt {E : Type*} [NormedAddCommGroup E] {u : Plane → E}
    (hu : MemLp u 2 volume) :
    eLpNorm u 2 volume = ENNReal.ofReal (Real.sqrt (∫ x : Plane, ‖u x‖ ^ 2)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have hi : Integrable (fun x : Plane => ‖u x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hu.1).mp hu
  have hl : (∫⁻ x : Plane, ‖u x‖ₑ ^ (2 : ENNReal).toReal) =
      ENNReal.ofReal (∫ x : Plane, ‖u x‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1; ext x
    rw [ENNReal.toReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact ENNReal.rpow_ofNat ‖u x‖ₑ 2
  have hnn : 0 ≤ ∫ x : Plane, ‖u x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [hl, ENNReal.toReal_ofNat, one_div,
    ENNReal.ofReal_rpow_of_nonneg hnn (by positivity), Real.sqrt_eq_rpow]
  congr 2; norm_num

lemma eLpNorm_two_toReal_eq_sqrt {E : Type*} [NormedAddCommGroup E] {u : Plane → E}
    (hu : MemLp u 2 volume) :
    (eLpNorm u 2 volume).toReal = Real.sqrt (∫ x : Plane, ‖u x‖ ^ 2) := by
  rw [eLpNorm_two_eq_ofReal_sqrt hu, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

lemma eLpNorm_two_toReal_sq_real {u : Plane → ℝ} (hu : MemLp u 2 volume) :
    (eLpNorm u 2 volume).toReal ^ 2 = ∫ x : Plane, u x ^ 2 := by
  rw [eLpNorm_two_toReal_eq_sqrt hu, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  simp_rw [Real.norm_eq_abs, sq_abs]

lemma besselWeight_pos (s : ℝ) (ξ : Plane) : 0 < besselWeight s ξ :=
  Real.rpow_pos_of_pos (by positivity) s

lemma besselWeight_le_one {s : ℝ} (hs : s ≤ 0) (ξ : Plane) : besselWeight s ξ ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖)]) hs

lemma besselWeight_add (s t : ℝ) (ξ : Plane) :
    besselWeight (s + t) ξ = besselWeight s ξ * besselWeight t ξ :=
  Real.rpow_add (by positivity) s t

lemma besselWeight_continuous (s : ℝ) : Continuous (besselWeight s) := by
  refine Continuous.rpow_const ?_ (fun ξ => Or.inl (by positivity))
  exact continuous_const.add ((continuous_const.mul continuous_norm).pow 2)

lemma contDiff_partialDeriv (i : Fin 2) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (partialDeriv i φ) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hφ.fderiv_right (by simp))

lemma tsupport_partialDeriv_subset (i : Fin 2) (φ : Plane → ℝ) :
    tsupport (partialDeriv i φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
    exact Function.notMem_support.mp fun h => hy (subset_closure h)
  exact hx (by simp [partialDeriv, hzero.fderiv_eq])

lemma partialDeriv_isTestFunction {Ω : Set Plane} (i : Fin 2) {φ : Plane → ℝ}
    (hφ : IsTestFunction Ω φ) : IsTestFunction Ω (partialDeriv i φ) :=
  ⟨contDiff_partialDeriv i hφ.1,
    hφ.2.1.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset i φ),
    (tsupport_partialDeriv_subset i φ).trans hφ.2.2⟩

noncomputable def planePairEquiv : (ℝ × ℝ) ≃ᵐ Plane :=
  MeasurableEquiv.finTwoArrow.symm.trans
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv

lemma plane_mp : MeasurePreserving planePairEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

noncomputable def eVec (i : Fin 2) : Plane := EuclideanSpace.single i 1

lemma planePairEquiv_eq (a b : ℝ) : planePairEquiv (a, b) = a • eVec 0 + b • eVec 1 := by
  ext j
  fin_cases j <;> simp [planePairEquiv, eVec]

lemma cont_planePairEquiv : Continuous planePairEquiv := by
  have heq : (planePairEquiv : ℝ × ℝ → Plane) = fun p => p.1 • eVec 0 + p.2 • eVec 1 :=
    funext fun p => planePairEquiv_eq p.1 p.2
  rw [heq]
  exact (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

lemma hasDerivAt_planePair_fst (a b : ℝ) :
    HasDerivAt (fun t : ℝ => planePairEquiv (t, b)) (eVec 0) a := by
  simp_rw [planePairEquiv_eq]
  simpa using ((hasDerivAt_id a).smul_const (eVec 0)).add_const (b • eVec 1)

lemma hasDerivAt_planePair_snd (a b : ℝ) :
    HasDerivAt (fun t : ℝ => planePairEquiv (a, t)) (eVec 1) b := by
  simp_rw [planePairEquiv_eq]
  simpa using ((hasDerivAt_id b).smul_const (eVec 1)).const_add (a • eVec 0)

lemma ibp_1d {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hcf : Continuous (deriv f)) (hcg : Continuous (deriv g)) (hsupp : HasCompactSupport g) :
    ∫ t : ℝ, f t * deriv g t = -∫ t : ℝ, deriv f t * g t := by
  have hprod : ∀ t : ℝ, HasDerivAt (fun s => f s * g s) (deriv f t * g t + f t * deriv g t) t :=
    fun t => (hf t).hasDerivAt.mul (hg t).hasDerivAt
  have hint1 : Integrable (fun t => deriv f t * g t) :=
    (hcf.mul hg.continuous).integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 : Integrable (fun t => f t * deriv g t) :=
    (hf.continuous.mul hcg).integrable_of_hasCompactSupport hsupp.deriv.mul_left
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hsupp.isCompact.isBounded with
    ⟨R, hR⟩
  let M : ℝ := max R 0 + 1
  have hMpos : 0 < M := by positivity
  have hRM : R < M := lt_of_le_of_lt (le_max_left R 0) (lt_add_one _)
  have hnot_tsupp : ∀ t : ℝ, M ≤ |t| → t ∉ tsupport g := by
    intro t ht hm
    have := hR hm
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hvan : ∀ t : ℝ, M ≤ |t| → g t = 0 := fun t ht =>
    Function.notMem_support.mp fun h => hnot_tsupp t ht (subset_tsupport g h)
  have hdvan : ∀ t : ℝ, M ≤ |t| → deriv g t = 0 := by
    intro t ht
    have hz : g =ᶠ[𝓝 t] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hnot_tsupp t ht)] with s hs
      exact Function.notMem_support.mp fun h => hs (subset_closure h)
    rw [hz.deriv_eq]; simp
  have hzero : ∫ t : ℝ, (deriv f t * g t + f t * deriv g t) = 0 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (-M) M) (fun t ht => by
      have hge : M ≤ |t| := by
        by_contra hlt; push Not at hlt
        exact ht ⟨(abs_lt.mp hlt).1, (abs_lt.mp hlt).2.le⟩
      simp [hvan t hge, hdvan t hge]),
      ← intervalIntegral.integral_of_le (by linarith : -M ≤ M),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod t)
        (hint1.add hint2).intervalIntegrable,
      hvan M (by rw [abs_of_pos hMpos]), hvan (-M) (by rw [abs_neg, abs_of_pos hMpos])]
    ring
  rw [integral_add hint1 hint2] at hzero
  linarith

lemma slice_compactSupport_fst {φ : Plane → ℝ} (hsupp : HasCompactSupport φ) (b : ℝ) :
    HasCompactSupport (fun t : ℝ => φ (planePairEquiv (t, b))) := by
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hsupp.isCompact.isBounded with
    ⟨R, hR⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -|R|) (b := |R|)) fun t hne => ?_
  have hm := hR (subset_tsupport φ hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  have hcoord : |t| ≤ ‖planePairEquiv (t, b)‖ := by
    have := PiLp.norm_apply_le (planePairEquiv (t, b)) 0
    simpa [planePairEquiv_eq, eVec, PiLp.single_apply] using this
  exact abs_le.mp (hcoord.trans (hm.trans (le_abs_self R)))

lemma slice_compactSupport_snd {φ : Plane → ℝ} (hsupp : HasCompactSupport φ) (a : ℝ) :
    HasCompactSupport (fun t : ℝ => φ (planePairEquiv (a, t))) := by
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hsupp.isCompact.isBounded with
    ⟨R, hR⟩
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -|R|) (b := |R|)) fun t hne => ?_
  have hm := hR (subset_tsupport φ hne)
  rw [Metric.mem_closedBall, dist_zero_right] at hm
  have hcoord : |t| ≤ ‖planePairEquiv (a, t)‖ := by
    have := PiLp.norm_apply_le (planePairEquiv (a, t)) 1
    simpa [planePairEquiv_eq, eVec, PiLp.single_apply] using this
  exact abs_le.mp (hcoord.trans (hm.trans (le_abs_self R)))

lemma ibp_plane (i : Fin 2) {V φ : Plane → ℝ}
    (hV : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ∫ x : Plane, V x * partialDeriv i φ x = -∫ x : Plane, partialDeriv i V x * φ x := by
  have hpdV := contDiff_partialDeriv i hV
  have hpdφ := contDiff_partialDeriv i hφ
  have hsupp_pd : HasCompactSupport (partialDeriv i φ) :=
    hsupp.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset i φ)
  have hintL : Integrable (fun p : ℝ × ℝ =>
      V (planePairEquiv p) * partialDeriv i φ (planePairEquiv p)) :=
    (plane_mp.integrable_comp_emb planePairEquiv.measurableEmbedding).mpr
      ((hV.continuous.mul hpdφ.continuous).integrable_of_hasCompactSupport hsupp_pd.mul_left)
  have hintR : Integrable (fun p : ℝ × ℝ =>
      partialDeriv i V (planePairEquiv p) * φ (planePairEquiv p)) :=
    (plane_mp.integrable_comp_emb planePairEquiv.measurableEmbedding).mpr
      ((hpdV.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left)
  have hIL := (plane_mp.integral_comp planePairEquiv.measurableEmbedding
    (fun x => V x * partialDeriv i φ x)).symm
  have hIR := (plane_mp.integral_comp planePairEquiv.measurableEmbedding
    (fun x => partialDeriv i V x * φ x)).symm
  rw [hIL, hIR]
  fin_cases i
  · rw [Measure.volume_eq_prod, integral_prod_symm _ hintL, integral_prod_symm _ hintR, ← integral_neg]
    congr 1; ext b
    have hdV : deriv (fun t => V (planePairEquiv (t, b))) =
        fun a => partialDeriv 0 V (planePairEquiv (a, b)) := funext fun a =>
      ((hV.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
        (hasDerivAt_planePair_fst a b)).deriv
    have hdφ : deriv (fun t => φ (planePairEquiv (t, b))) =
        fun a => partialDeriv 0 φ (planePairEquiv (a, b)) := funext fun a =>
      ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
        (hasDerivAt_planePair_fst a b)).deriv
    have hcb : Continuous (fun t : ℝ => planePairEquiv (t, b)) :=
      cont_planePairEquiv.comp (continuous_id.prodMk continuous_const)
    have hibp := ibp_1d
      (fun a => ((hV.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
        (hasDerivAt_planePair_fst a b)).differentiableAt)
      (fun a => ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
        (hasDerivAt_planePair_fst a b)).differentiableAt)
      (hdV.symm ▸ (contDiff_partialDeriv 0 hV).continuous.comp hcb)
      (hdφ.symm ▸ (contDiff_partialDeriv 0 hφ).continuous.comp hcb)
      (slice_compactSupport_fst hsupp b)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans
      (hibp.trans (congr_arg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))))
    · exact congr_arg (V _ * ·) (congr_fun hdφ t).symm
    · exact congr_arg (· * φ _) (congr_fun hdV t)
  · rw [Measure.volume_eq_prod, integral_prod _ hintL, integral_prod _ hintR, ← integral_neg]
    congr 1; ext a
    have hdV : deriv (fun t => V (planePairEquiv (a, t))) =
        fun b => partialDeriv 1 V (planePairEquiv (a, b)) := funext fun b =>
      ((hV.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt b
        (hasDerivAt_planePair_snd a b)).deriv
    have hdφ : deriv (fun t => φ (planePairEquiv (a, t))) =
        fun b => partialDeriv 1 φ (planePairEquiv (a, b)) := funext fun b =>
      ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt b
        (hasDerivAt_planePair_snd a b)).deriv
    have hca : Continuous (fun t : ℝ => planePairEquiv (a, t)) :=
      cont_planePairEquiv.comp (continuous_const.prodMk continuous_id)
    have hibp := ibp_1d
      (fun b => ((hV.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt b
        (hasDerivAt_planePair_snd a b)).differentiableAt)
      (fun b => ((hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt b
        (hasDerivAt_planePair_snd a b)).differentiableAt)
      (hdV.symm ▸ (contDiff_partialDeriv 1 hV).continuous.comp hca)
      (hdφ.symm ▸ (contDiff_partialDeriv 1 hφ).continuous.comp hca)
      (slice_compactSupport_snd hsupp a)
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans
      (hibp.trans (congr_arg Neg.neg (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))))
    · exact congr_arg (V _ * ·) (congr_fun hdφ t).symm
    · exact congr_arg (· * φ _) (congr_fun hdV t)

noncomputable def toComplexSchwartz (ψ : SchwartzMap Plane ℝ) : SchwartzMap Plane ℂ :=
  (SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)) ψ

lemma toComplexSchwartz_apply (ψ : SchwartzMap Plane ℝ) (x : Plane) :
    toComplexSchwartz ψ x = (ψ x : ℂ) := rfl

lemma fourierInv_schwartz_coe (ψ : SchwartzMap Plane ℝ) :
    FourierTransform.fourierInv (fun x : Plane => (ψ x : ℂ)) =
      ⇑(FourierTransform.fourierInv (toComplexSchwartz ψ)) := by
  rw [SchwartzMap.fourierInv_coe]; rfl

lemma fourier_schwartz_coe (ψ : SchwartzMap Plane ℝ) :
    FourierTransform.fourier (fun x : Plane => (ψ x : ℂ)) =
      ⇑(FourierTransform.fourier (toComplexSchwartz ψ)) := by
  rw [SchwartzMap.fourier_coe]; rfl

lemma schwartz_parseval (w ψ : SchwartzMap Plane ℝ) :
    ((∫ x : Plane, w x * ψ x : ℝ) : ℂ) =
      ∫ ξ : Plane, FourierTransform.fourier (fun x : Plane => (w x : ℂ)) ξ *
        FourierTransform.fourierInv (fun x : Plane => (ψ x : ℂ)) ξ := by
  let wC : SchwartzMap Plane ℂ := toComplexSchwartz w
  let ψC : SchwartzMap Plane ℂ := toComplexSchwartz ψ
  let fw : SchwartzMap Plane ℂ := FourierTransform.fourier wC
  have hprod_int : Integrable (fun p : Plane × Plane =>
      fw p.1 * (↑(Real.fourierChar (inner ℝ p.2 p.1)) * ψC p.2))
      (volume.prod volume) := by
    refine (fw.integrable.norm.mul_prod ψC.integrable.norm).mono' ?_
      (Filter.Eventually.of_forall fun p => by simp [norm_fourierChar_coe])
    refine (fw.continuous.comp continuous_fst).aestronglyMeasurable.mul ?_
    exact ((continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_snd.inner continuous_fst))).mul
      (ψC.continuous.comp continuous_snd)).aestronglyMeasurable
  have hrhs : ∫ ξ : Plane, FourierTransform.fourier (fun x : Plane => (w x : ℂ)) ξ *
      FourierTransform.fourierInv (fun x : Plane => (ψ x : ℂ)) ξ =
      ∫ ξ : Plane, ∫ x : Plane, fw ξ * (↑(Real.fourierChar (inner ℝ x ξ)) * ψC x) := by
    congr 1; ext ξ
    rw [fourier_schwartz_coe, Real.fourierInv_eq, ← integral_const_mul]
    simp [fw, wC, ψC, toComplexSchwartz_apply, Circle.smul_def]
  rw [hrhs, integral_integral_swap hprod_int]
  have hlhs : ∫ x : Plane, ∫ ξ : Plane, fw ξ * (↑(Real.fourierChar (inner ℝ x ξ)) * ψC x) =
      ∫ x : Plane, wC x * ψC x := by
    congr 1; ext x
    have hpull : (fun ξ : Plane => fw ξ * (↑(Real.fourierChar (inner ℝ x ξ)) * ψC x)) =
        fun ξ : Plane => (Real.fourierChar (inner ℝ ξ x) • fw ξ) * ψC x := by
      ext ξ; rw [real_inner_comm x ξ, Circle.smul_def]; ring
    rw [hpull, integral_mul_const]
    have hinv : (∫ ξ : Plane, Real.fourierChar (inner ℝ ξ x) • fw ξ) = wC x := by
      rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe]
      exact congr_arg (fun g : SchwartzMap Plane ℂ => g x)
        (FourierTransform.fourierInv_fourier_eq wC)
    rw [hinv]
  rw [hlhs]
  have hcast : (fun x : Plane => wC x * ψC x) = fun x => ((w x * ψ x : ℝ) : ℂ) := by
    ext x; simp [wC, ψC, toComplexSchwartz_apply]
  rw [hcast]; exact (integral_ofReal).symm

noncomputable def boundedToTempDist (V : Plane → ℝ) (hmeas : AEStronglyMeasurable V volume)
    (M : ℝ) (hM : 0 ≤ M) (hbd : ∀ x : Plane, |V x| ≤ M) :
    SchwartzMap Plane ℝ →L[ℝ] ℝ :=
  SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℝ) (𝕜' := ℝ) (σ := RingHom.id ℝ)
    (fun ψ : SchwartzMap Plane ℝ => ∫ x : Plane, V x * ψ x)
    (fun ψ₁ ψ₂ => by
      have hint : ∀ ψ : SchwartzMap Plane ℝ, Integrable (fun x => V x * ψ x) volume := fun ψ =>
        (ψ.integrable.norm.const_mul M).mono' (hmeas.mul ψ.continuous.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _))
      simp_rw [add_apply, mul_add]
      exact integral_add (hint ψ₁) (hint ψ₂))
    (fun c ψ => by
      simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
      have : (fun x => V x * (c * ψ x)) = fun x => c * (V x * ψ x) := by ext x; ring
      rw [this, integral_const_mul])
    (by
      let m : ℕ := (volume : Measure Plane).integrablePower
      let K : ℝ := 2 ^ m * ∫ x : Plane, (1 + ‖x‖) ^ (-(m : ℝ))
      let s : Finset (ℕ × ℕ) := {(0, 0), (m, 0)}
      have hK : 0 ≤ K := mul_nonneg (by positivity)
        (integral_nonneg fun x => Real.rpow_nonneg (by positivity) _)
      refine ⟨s, 2 * M * K, by positivity, fun ψ => ?_⟩
      have h1 : ‖∫ x : Plane, V x * ψ x‖ ≤ M * ∫ x : Plane, ‖ψ x‖ := by
        calc ‖∫ x : Plane, V x * ψ x‖
            ≤ ∫ x : Plane, ‖V x * ψ x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x : Plane, M * ‖ψ x‖ := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (ψ.integrable.norm.const_mul M) (Filter.Eventually.of_forall fun x => ?_)
              dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hbd x) (abs_nonneg _)
          _ = M * ∫ x : Plane, ‖ψ x‖ := integral_const_mul M _
      have h2 : ∫ x : Plane, ‖ψ x‖ ≤ K *
          (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ (0 + m) 0 ψ) := by
        simpa [K, m] using SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ
          (volume : Measure Plane) ψ 0 0
      have hs0 : SchwartzMap.seminorm ℝ 0 0 ψ ≤
          (s.sup (schwartzSeminormFamily ℝ Plane ℝ)) ψ :=
        Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ Plane ℝ)
          (by simp [s] : (0, 0) ∈ s)) ψ
      have hsm : SchwartzMap.seminorm ℝ (0 + m) 0 ψ ≤
          (s.sup (schwartzSeminormFamily ℝ Plane ℝ)) ψ := by
        rw [zero_add]
        exact Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℝ Plane ℝ)
          (by simp [s] : (m, 0) ∈ s)) ψ
      calc ‖∫ x : Plane, V x * ψ x‖
          ≤ M * (K * (SchwartzMap.seminorm ℝ 0 0 ψ + SchwartzMap.seminorm ℝ (0 + m) 0 ψ)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hM)
        _ ≤ M * (K * (2 * (s.sup (schwartzSeminormFamily ℝ Plane ℝ)) ψ)) := by
            gcongr; linarith
        _ = 2 * M * K * (s.sup (schwartzSeminormFamily ℝ Plane ℝ)) ψ := by ring)

lemma boundedToTempDist_apply (V : Plane → ℝ) (hmeas : AEStronglyMeasurable V volume)
    (M : ℝ) (hM : 0 ≤ M) (hbd : ∀ x : Plane, |V x| ≤ M) (ψ : SchwartzMap Plane ℝ) :
    boundedToTempDist V hmeas M hM hbd ψ = ∫ x : Plane, V x * ψ x := rfl

lemma smooth_memHsDomain {Ω : Set Plane} (hcomp : IsCompact (closure Ω))
    {s : ℝ} (hs : s ≤ 0) {v : Plane → ℝ} (hv : MemSmoothClosure Ω v) :
    MemHsDomain Ω s (toDistribution Ω v) := by
  rcases hv with ⟨V, hV, heq⟩
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hcomp.isBounded with ⟨R, hR⟩
  let r₁ : ℝ := max R 0 + 1
  let b : ContDiffBump (0 : Plane) := ⟨r₁, r₁ + 1, by positivity, lt_add_one r₁⟩
  let W : Plane → ℝ := fun x => b x * V x
  have hWdiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W := b.contDiff.mul hV
  have hWsupp : HasCompactSupport W := b.hasCompactSupport.mul_right
  let w : SchwartzMap Plane ℝ := hWsupp.toSchwartzMap hWdiff
  rcases w.toBoundedContinuousFunction.isBounded_range.exists_norm_le with ⟨M, hM⟩
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hbd : ∀ x : Plane, |W x| ≤ max M 0 := fun x =>
    (hM (w x) ⟨x, rfl⟩).trans (le_max_left M 0)
  let U : SchwartzMap Plane ℝ →L[ℝ] ℝ :=
    boundedToTempDist W hWdiff.continuous.aestronglyMeasurable (max M 0) hM0 hbd
  let fw : SchwartzMap Plane ℂ := FourierTransform.fourier (toComplexSchwartz w)
  refine ⟨U, ⟨⇑fw, fw.continuous.aestronglyMeasurable, ?_, ?_⟩, ?_⟩
  · have hfw2 : Integrable (fun ξ : Plane => ‖fw ξ‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm fw.continuous.aestronglyMeasurable).mp (fw.memLp 2 volume)
    refine hfw2.mono' ((besselWeight_continuous s).aestronglyMeasurable.mul
      (fw.continuous.norm.pow 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (besselWeight_pos s ξ).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (besselWeight_le_one hs ξ)
  · intro ψ
    rw [boundedToTempDist_apply]
    have hp := schwartz_parseval w ψ
    rw [fourier_schwartz_coe] at hp
    exact hp
  · ext φ
    simp only [restrictToDomain, toDistribution, U, boundedToTempDist_apply]
    have hvan : ∀ x ∉ Ω, W x * φ.1 x = 0 := by
      intro x hx
      have : φ.1 x = 0 := Function.notMem_support.mp fun hm => hx (φ.2.2.2 (subset_tsupport _ hm))
      simp [this]
    have hvan2 : ∀ x ∉ Ω, v x * φ.1 x = 0 := by
      intro x hx
      have : φ.1 x = 0 := Function.notMem_support.mp fun hm => hx (φ.2.2.2 (subset_tsupport _ hm))
      simp [this]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvan2]
    congr 1; ext x
    by_cases hx : x ∈ Ω
    · have hxcl : x ∈ closure Ω := subset_closure hx
      have hbx : b x = 1 := b.one_of_mem_closedBall (Metric.closedBall_subset_closedBall
        (by linarith [le_max_left R 0]) (hR hxcl))
      change b x * V x * φ.1 x = v x * φ.1 x
      rw [hbx, one_mul, heq hxcl]
    · have h0 : φ.1 x = 0 := Function.notMem_support.mp fun hm => hx (φ.2.2.2 (subset_tsupport _ hm))
      change W x * φ.1 x = v x * φ.1 x
      rw [h0, mul_zero, mul_zero]

lemma smooth_hasWeakDiv {Ω : Set Plane} (hopen : IsOpen Ω) (hcomp : IsCompact (closure Ω))
    (hvol : volume Ω < ⊤) {v : (Plane → ℝ) × (Plane → ℝ)}
    {V₁ V₂ : Plane → ℝ} (hV₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V₁)
    (hV₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V₂)
    (heq₁ : Set.EqOn v.1 V₁ (closure Ω)) (heq₂ : Set.EqOn v.2 V₂ (closure Ω)) :
    HasWeakDiv Ω (pairToDistribution Ω v)
      (fun x => partialDeriv 0 V₁ x + partialDeriv 1 V₂ x) := by
  let g : Plane → ℝ := fun x => partialDeriv 0 V₁ x + partialDeriv 1 V₂ x
  have hgcont : Continuous g :=
    (contDiff_partialDeriv 0 hV₁).continuous.add (contDiff_partialDeriv 1 hV₂).continuous
  have hmem : MemLp g 2 (volume.restrict Ω) := by
    rcases hcomp.exists_bound_of_continuousOn hgcont.continuousOn with ⟨C, hC⟩
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol]⟩
    exact MemLp.of_bound hgcont.aestronglyMeasurable C
      ((ae_restrict_iff' hopen.measurableSet).mpr
        (Filter.Eventually.of_forall fun x hx => hC x (subset_closure hx)))
  refine ⟨hmem, fun φ h₁ h₂ => ?_⟩
  have hterm : ∀ (i : Fin 2) (vi Vi : Plane → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Vi → Set.EqOn vi Vi (closure Ω) →
      (hm : IsTestFunction Ω (partialDeriv i φ.1)) →
      toDistribution Ω vi ⟨partialDeriv i φ.1, hm⟩ =
        -∫ x in Ω, partialDeriv i Vi x * φ.1 x := by
    intro i vi Vi hVi heqi hm
    simp only [toDistribution]
    have hL : ∫ x in Ω, vi x * partialDeriv i φ.1 x =
        ∫ x : Plane, Vi x * partialDeriv i φ.1 x := by
      have hcongr : ∫ x in Ω, vi x * partialDeriv i φ.1 x =
          ∫ x in Ω, Vi x * partialDeriv i φ.1 x :=
        setIntegral_congr_fun hopen.measurableSet fun x hx => by rw [heqi (subset_closure hx)]
      rw [hcongr]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : partialDeriv i φ.1 x = 0 :=
        Function.notMem_support.mp fun hs => hx (hm.2.2 (subset_tsupport _ hs))
      simp [this]
    have hR : ∫ x in Ω, partialDeriv i Vi x * φ.1 x =
        ∫ x : Plane, partialDeriv i Vi x * φ.1 x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : φ.1 x = 0 :=
        Function.notMem_support.mp fun hs => hx (φ.2.2.2 (subset_tsupport _ hs))
      simp [this]
    rw [hL, hR, ibp_plane i hVi φ.2.1 φ.2.2.1]
  simp only [pairToDistribution]
  rw [hterm 0 v.1 V₁ hV₁ heq₁ h₁, hterm 1 v.2 V₂ hV₂ heq₂ h₂]
  have hint0 : Integrable (fun x => partialDeriv 0 V₁ x * φ.1 x) (volume.restrict Ω) :=
    (((contDiff_partialDeriv 0 hV₁).continuous.mul φ.2.1.continuous).integrable_of_hasCompactSupport
      φ.2.2.1.mul_left).integrableOn
  have hint1 : Integrable (fun x => partialDeriv 1 V₂ x * φ.1 x) (volume.restrict Ω) :=
    (((contDiff_partialDeriv 1 hV₂).continuous.mul φ.2.1.continuous).integrable_of_hasCompactSupport
      φ.2.2.1.mul_left).integrableOn
  have hsum : ∫ x in Ω, g x * φ.1 x =
      (∫ x in Ω, partialDeriv 0 V₁ x * φ.1 x) + ∫ x in Ω, partialDeriv 1 V₂ x * φ.1 x := by
    simp_rw [g, add_mul]
    exact integral_add hint0 hint1
  linarith

/-! ### Section 3: L² dilation and mollification convergence -/

lemma l2_dilate_tendsto_real (x₀ : Plane) {f : Plane → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun lam : ℝ => (eLpNorm (fun x => f (dilate x₀ lam x) - f x) 2 volume).toReal)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε8 : (0 : ENNReal) ≠ ENNReal.ofReal (ε / 8) := ne_of_lt (ENNReal.ofReal_pos.mpr (by linarith))
  rcases hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε8.symm with
    ⟨h, hsupp, hfh, hcont, hmemh⟩
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hsupp.isCompact.isBounded with
    ⟨R, hR⟩
  let R₁ : ℝ := max (max R ‖x₀‖) 0 + 1
  have hR₁pos : 0 < R₁ := by positivity
  let B : Set Plane := Metric.closedBall x₀ (4 * R₁)
  have hBvol : volume B < ⊤ := isCompact_closedBall x₀ (4 * R₁) |>.measure_lt_top
  let vB : ℝ := (volume B).toReal
  have hvB : 0 ≤ Real.sqrt vB := Real.sqrt_nonneg _
  have huc : UniformContinuous h := hsupp.uniformContinuous_of_continuous hcont
  let η : ℝ := ε / (4 * (Real.sqrt vB + 1))
  rcases Metric.uniformContinuous_iff.mp huc η (by positivity) with ⟨δ₀, hδ₀, hδh⟩
  let lam₀ : ℝ := max (1 / 2) (1 - δ₀ / (4 * R₁ + 1))
  have hlam₀ : lam₀ < 1 := max_lt (by norm_num) (by linarith [div_pos hδ₀ (by positivity : 0 < 4 * R₁ + 1)])
  have hev : Set.Ioo lam₀ 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT hlam₀
  filter_upwards [hev] with lam ⟨hgt, hlt⟩
  have hlam_half : 1 / 2 < lam := lt_of_le_of_lt (le_max_left _ _) hgt
  have hlam_pos : 0 < lam := by linarith
  have h1mlam : 1 - lam < δ₀ / (4 * R₁ + 1) := by
    have : 1 - δ₀ / (4 * R₁ + 1) < lam := lt_of_le_of_lt (le_max_right _ _) hgt
    linarith
  have hdil_diff : eLpNorm (fun x => f (dilate x₀ lam x) - h (dilate x₀ lam x)) 2 volume ≤
      ENNReal.ofReal (ε / 4) := by
    have heq : (fun x => f (dilate x₀ lam x) - h (dilate x₀ lam x)) =
        fun x => (f - h) (dilate x₀ lam x) := rfl
    rw [heq, eLpNorm_comp_dilate x₀ hlam_pos (hf.sub hmemh).1]
    calc ENNReal.ofReal lam⁻¹ * eLpNorm (f - h) 2 volume
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (ε / 8) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal
            (inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2) (by linarith))) hfh
      _ = ENNReal.ofReal (ε / 4) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hh_diff : eLpNorm (fun x => h (dilate x₀ lam x) - h x) 2 volume ≤
      ENNReal.ofReal (ε / 4) := by
    have hvan : ∀ x ∉ B, h (dilate x₀ lam x) - h x = 0 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      push Not at hx
      have hRle : R < R₁ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_add_one _)
      have hx₀le : ‖x₀‖ < R₁ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_add_one _)
      have hxout : R < ‖x‖ := by
        have htri : ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
        linarith
      have hdout : R < ‖dilate x₀ lam x‖ := by
        have h1 : ‖lam • (x - x₀)‖ = lam * ‖x - x₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
        have h2 : 2 * R₁ < lam * ‖x - x₀‖ := by nlinarith
        have h3 : ‖dilate x₀ lam x‖ ≥ ‖lam • (x - x₀)‖ - ‖x₀‖ := by
          have := norm_sub_le (x₀ + lam • (x - x₀)) x₀
          simpa [dilate] using this
        linarith
      have hhx : h x = 0 := Function.notMem_support.mp fun hs => by
        have := hR (subset_tsupport h hs)
        rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
      have hhd : h (dilate x₀ lam x) = 0 := Function.notMem_support.mp fun hs => by
        have := hR (subset_tsupport h hs)
        rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
      simp [hhx, hhd]
    have hpt : ∀ x ∈ B, ‖h (dilate x₀ lam x) - h x‖ ≤ η := by
      intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have hdist : dist (dilate x₀ lam x) x < δ₀ := by
        rw [dist_eq_norm]
        have : dilate x₀ lam x - x = (-(1 - lam)) • (x - x₀) := by
          simp [dilate, sub_smul]; abel
        rw [this, norm_smul, norm_neg, Real.norm_of_nonneg (sub_pos.mpr hlt).le]
        calc (1 - lam) * ‖x - x₀‖ ≤ (1 - lam) * (4 * R₁) :=
              mul_le_mul_of_nonneg_left hx (sub_pos.mpr hlt).le
          _ < δ₀ / (4 * R₁ + 1) * (4 * R₁ + 1) := by
              exact mul_lt_mul' h1mlam.le (lt_add_one _) (by positivity)
                (div_pos hδ₀ (by positivity))
          _ = δ₀ := div_mul_cancel₀ δ₀ (by positivity)
      exact (hδh hdist).le
    have hres : eLpNorm (fun x => h (dilate x₀ lam x) - h x) 2 volume =
        eLpNorm (fun x => h (dilate x₀ lam x) - h x) 2 (volume.restrict B) := by
      symm
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict Metric.isClosed_closedBall.measurableSet]
      congr 1; ext x
      by_cases hx : x ∈ B
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx, hvan x hx]
    rw [hres]
    calc eLpNorm (fun x => h (dilate x₀ lam x) - h x) 2 (volume.restrict B)
        ≤ volume.restrict B Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal η := by
          exact eLpNorm_le_of_ae_bound ((ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mpr
            (Filter.Eventually.of_forall hpt))
      _ = ENNReal.ofReal (Real.sqrt vB * η) := by
          have hvBeq : volume.restrict B Set.univ = ENNReal.ofReal vB := by
            rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal hBvol.ne]
          rw [hvBeq, ENNReal.toReal_ofNat,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
            ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ ≤ ENNReal.ofReal (ε / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [η]
          have : Real.sqrt vB / (Real.sqrt vB + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          calc Real.sqrt vB * (ε / (4 * (Real.sqrt vB + 1)))
              = (ε / 4) * (Real.sqrt vB / (Real.sqrt vB + 1)) := by
                have hpos : Real.sqrt vB + 1 ≠ 0 := by positivity
                field_simp [hpos]
            _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left this (by linarith)
            _ = ε / 4 := mul_one _
  have htri : eLpNorm (fun x => f (dilate x₀ lam x) - f x) 2 volume ≤
      ENNReal.ofReal (5 * ε / 8) := by
    have hdecomp : (fun x => f (dilate x₀ lam x) - f x) =
        (fun x => (f (dilate x₀ lam x) - h (dilate x₀ lam x)) +
          (h (dilate x₀ lam x) - h x)) + (h - f) := by
      ext x; simp
    have hm1 := (memLp_comp_dilate x₀ hlam_pos hf).sub (memLp_comp_dilate x₀ hlam_pos hmemh)
    have hm2 := (memLp_comp_dilate x₀ hlam_pos hmemh).sub hmemh
    have hm3 := hmemh.sub hf
    have hhf : eLpNorm (h - f) 2 volume = eLpNorm (f - h) 2 volume := by
      rw [show h - f = -(f - h) by ext x; simp, eLpNorm_neg]
    rw [hdecomp]
    calc eLpNorm ((fun x => (f (dilate x₀ lam x) - h (dilate x₀ lam x)) +
            (h (dilate x₀ lam x) - h x)) + (h - f)) 2 volume
        ≤ eLpNorm (fun x => (f (dilate x₀ lam x) - h (dilate x₀ lam x)) +
            (h (dilate x₀ lam x) - h x)) 2 volume + eLpNorm (h - f) 2 volume :=
          eLpNorm_add_le (hm1.1.add hm2.1) hm3.1 (by norm_num)
      _ ≤ (eLpNorm (fun x => f (dilate x₀ lam x) - h (dilate x₀ lam x)) 2 volume +
            eLpNorm (fun x => h (dilate x₀ lam x) - h x) 2 volume) +
            eLpNorm (f - h) 2 volume := by
          rw [hhf]; gcongr; exact eLpNorm_add_le hm1.1 hm2.1 (by norm_num)
      _ ≤ (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) + ENNReal.ofReal (ε / 8) := by
          gcongr
      _ = ENNReal.ofReal (5 * ε / 8) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have hle : (eLpNorm (fun x => f (dilate x₀ lam x) - f x) 2 volume).toReal ≤ 5 * ε / 8 := by
    rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ 5 * ε / 8)]
    exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt htri ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr htri
  linarith

lemma l2_dilate_tendsto_complex (x₀ : Plane) {w : Plane → ℂ} (hw : MemLp w 2 volume) :
    Tendsto (fun lam : ℝ => ∫ ξ : Plane, ‖w (dilate x₀ lam ξ) - w ξ‖ ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hre : MemLp (fun ξ => (w ξ).re) 2 volume := Complex.reCLM.lipschitz.comp_memLp Complex.reCLM.map_zero hw
  have him : MemLp (fun ξ => (w ξ).im) 2 volume := Complex.imCLM.lipschitz.comp_memLp Complex.imCLM.map_zero hw
  have h1 := ((continuous_pow 2).tendsto 0).comp (l2_dilate_tendsto_real x₀ hre)
  have h2 := ((continuous_pow 2).tendsto 0).comp (l2_dilate_tendsto_real x₀ him)
  have hsum := h1.add h2
  simp only [Function.comp_def, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with lam hlam
  have hmre := (memLp_comp_dilate x₀ hlam.1 hre).sub hre
  have hmim := (memLp_comp_dilate x₀ hlam.1 him).sub him
  change (eLpNorm ((fun ξ => (w (dilate x₀ lam ξ)).re) - (fun ξ => (w ξ).re)) 2 volume).toReal ^ 2 +
    (eLpNorm ((fun ξ => (w (dilate x₀ lam ξ)).im) - (fun ξ => (w ξ).im)) 2 volume).toReal ^ 2 = _
  rw [eLpNorm_two_toReal_sq_real hmre, eLpNorm_two_toReal_sq_real hmim,
    ← integral_add hmre.integrable_sq hmim.integrable_sq]
  congr 1; ext ξ
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

noncomputable def stdBump : ContDiffBump (0 : Plane) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

noncomputable def rho : Plane → ℝ := stdBump.normed volume

lemma rho_contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rho := stdBump.contDiff_normed

lemma rho_nonneg (z : Plane) : 0 ≤ rho z := stdBump.nonneg_normed z

lemma rho_support : Function.support rho = Metric.ball (0 : Plane) 1 :=
  stdBump.support_normed_eq

lemma rho_hasCompactSupport : HasCompactSupport rho := by
  exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Plane) 1)
    (rho_support.symm ▸ Metric.ball_subset_closedBall)

lemma rho_integral : ∫ z : Plane, rho z = 1 := stdBump.integral_normed

noncomputable def rhoSchwartz : SchwartzMap Plane ℝ :=
  rho_hasCompactSupport.toSchwartzMap rho_contDiff

noncomputable def rhoHat : SchwartzMap Plane ℂ :=
  FourierTransform.fourier (toComplexSchwartz rhoSchwartz)

lemma rhoHat_apply (ξ : Plane) :
    rhoHat ξ = ∫ z : Plane, Real.fourierChar (-inner ℝ z ξ) • (rho z : ℂ) := by
  change FourierTransform.fourier (toComplexSchwartz rhoSchwartz) ξ = _
  rw [SchwartzMap.fourier_coe, Real.fourier_eq]
  rfl

lemma rhoHat_zero : rhoHat 0 = 1 := by
  rw [rhoHat_apply]
  have : (fun z : Plane => Real.fourierChar (-inner ℝ z (0 : Plane)) • (rho z : ℂ)) =
      fun z => (rho z : ℂ) := by ext z; simp
  rw [this, show (∫ z : Plane, (rho z : ℂ)) = ((∫ z : Plane, rho z : ℝ) : ℂ) from integral_ofReal,
    rho_integral, Complex.ofReal_one]

lemma rhoHat_norm_le_one (ξ : Plane) : ‖rhoHat ξ‖ ≤ 1 := by
  rw [rhoHat_apply]
  calc ‖∫ z : Plane, Real.fourierChar (-inner ℝ z ξ) • (rho z : ℂ)‖
      ≤ ∫ z : Plane, ‖Real.fourierChar (-inner ℝ z ξ) • (rho z : ℂ)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ z : Plane, rho z := by
        congr 1; ext z
        change ‖(↑(Real.fourierChar (-inner ℝ z ξ)) : ℂ) * (rho z : ℂ)‖ = rho z
        rw [norm_mul, norm_fourierChar_coe, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (rho_nonneg z)]
    _ = 1 := rho_integral

noncomputable def rhoScaled (η : ℝ) (z : Plane) : ℝ :=
  η⁻¹ ^ 2 * rho (η⁻¹ • z)

lemma rhoScaled_contDiff {η : ℝ} : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rhoScaled η) :=
  contDiff_const.mul (rho_contDiff.comp (contDiff_id.const_smul η⁻¹))

lemma rhoScaled_nonneg {η : ℝ} (z : Plane) : 0 ≤ rhoScaled η z :=
  mul_nonneg (sq_nonneg _) (rho_nonneg _)

lemma rhoScaled_eq_zero {η : ℝ} (hη : 0 < η) {z : Plane} (hz : η ≤ ‖z‖) :
    rhoScaled η z = 0 := by
  have hnot : η⁻¹ • z ∉ Function.support rho := by
    rw [rho_support, Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hη).le]
    push Not
    exact (one_le_inv_mul₀ hη).mpr hz
  simp [rhoScaled, Function.notMem_support.mp hnot]

lemma rhoScaled_tsupport_subset {η : ℝ} (hη : 0 < η) :
    tsupport (rhoScaled η) ⊆ Metric.closedBall (0 : Plane) η := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push Not at hgt
  exact hz (rhoScaled_eq_zero hη hgt.le)

lemma rhoScaled_hasCompactSupport {η : ℝ} (hη : 0 < η) : HasCompactSupport (rhoScaled η) :=
  (isCompact_closedBall (0 : Plane) η).of_isClosed_subset isClosed_closure
    (rhoScaled_tsupport_subset hη)

lemma rhoScaled_integral {η : ℝ} (hη : 0 < η) : ∫ z : Plane, rhoScaled η z = 1 := by
  simp only [rhoScaled]
  rw [integral_const_mul]
  have hcomp := integral_comp_dilate (0 : Plane) (inv_pos.mpr hη) rho
  simp only [dilate, sub_zero, zero_add, inv_inv, smul_eq_mul] at hcomp
  rw [hcomp, rho_integral, mul_one, inv_pow, inv_mul_cancel₀ (by positivity)]

lemma rhoScaled_integrable {η : ℝ} (hη : 0 < η) : Integrable (rhoScaled η) volume :=
  rhoScaled_contDiff.continuous.integrable_of_hasCompactSupport (rhoScaled_hasCompactSupport hη)

noncomputable def mollify (f : Plane → ℝ) (η : ℝ) (x : Plane) : ℝ :=
  ∫ y : Plane, f y * rhoScaled η (x - y)

lemma mollify_eq_sub (f : Plane → ℝ) (η : ℝ) (x : Plane) :
    mollify f η x = ∫ z : Plane, f (x - z) * rhoScaled η z := by
  simpa [mollify] using (integral_sub_left_eq_self
    (fun y => f y * rhoScaled η (x - y)) volume x).symm

lemma mollify_memLp_and_le {f : Plane → ℝ} (hf : MemLp f 2 volume) {η : ℝ} (hη : 0 < η) :
    MemLp (mollify f η) 2 volume ∧ eLpNorm (mollify f η) 2 volume ≤ eLpNorm f 2 volume := by
  have hprod_meas : AEStronglyMeasurable (fun p : Plane × Plane => f (p.1 - p.2))
      (volume.prod volume) :=
    hf.1.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving)
  have hker_meas : AEStronglyMeasurable (fun p : Plane × Plane =>
      f (p.1 - p.2) * rhoScaled η p.2) (volume.prod volume) :=
    hprod_meas.mul (rhoScaled_contDiff.continuous.comp continuous_snd).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (mollify f η) volume := by
    have heq : mollify f η = fun x => ∫ z, f (x - z) * rhoScaled η z := by
      ext x; exact mollify_eq_sub f η x
    rw [heq]; exact hker_meas.integral_prod_right'
  have hsq_int : Integrable (fun p : Plane × Plane => (f (p.1 - p.2)) ^ 2 * rhoScaled η p.2)
      (volume.prod volume) := by
    have hpm : AEStronglyMeasurable (fun p : Plane × Plane =>
        f (p.1 - p.2) ^ 2 * rhoScaled η p.2) (volume.prod volume) :=
      (hprod_meas.pow 2).mul (rhoScaled_contDiff.continuous.comp continuous_snd).aestronglyMeasurable
    rw [integrable_prod_iff' hpm]
    refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
    · exact ((hf.integrable_sq.comp_sub_right z).mul_const (rhoScaled η z))
    · have : (fun z => ∫ x, ‖f (x - z) ^ 2 * rhoScaled η z‖) =
          fun z => (∫ x, f x ^ 2) * rhoScaled η z := by
        ext z
        simp_rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (rhoScaled_nonneg z)]
        rw [integral_mul_const, integral_sub_right_eq_self (fun x => f x ^ 2) z]
      rw [this]
      exact (rhoScaled_integrable hη).const_mul _
  have hae_cs : ∀ᵐ x : Plane, (mollify f η x) ^ 2 ≤ ∫ z, f (x - z) ^ 2 * rhoScaled η z := by
    filter_upwards [hsq_int.prod_right_ae] with x hx
    rw [mollify_eq_sub]
    let I : ℝ := ∫ z, f (x - z) ^ 2 * rhoScaled η z
    have hInn : 0 ≤ I := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (rhoScaled_nonneg z)
    have hquad : ∀ t : ℝ, 0 < t →
        |∫ z, f (x - z) * rhoScaled η z| ≤ (t * I + t⁻¹) / 2 := by
      intro t ht
      have hdom : Integrable (fun z =>
          (t * f (x - z) ^ 2 * rhoScaled η z + t⁻¹ * rhoScaled η z) / 2) volume :=
        (((hx.const_mul t).congr (Filter.Eventually.of_forall fun z => by dsimp; ring)).add
          ((rhoScaled_integrable hη).const_mul t⁻¹)).div_const 2
      calc |∫ z, f (x - z) * rhoScaled η z|
          ≤ ∫ z, ‖f (x - z) * rhoScaled η z‖ :=
            Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ z, (t * f (x - z) ^ 2 * rhoScaled η z + t⁻¹ * rhoScaled η z) / 2 := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              hdom (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (rhoScaled_nonneg z)]
            have ham : 2 * |f (x - z)| ≤ t * f (x - z) ^ 2 + t⁻¹ := by
              have hsq : 0 ≤ (Real.sqrt t * |f (x - z)| - (Real.sqrt t)⁻¹) ^ 2 := sq_nonneg _
              have hst : Real.sqrt t * (Real.sqrt t)⁻¹ = 1 :=
                mul_inv_cancel₀ (Real.sqrt_pos.mpr ht).ne'
              have hst2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
              have hst2i : (Real.sqrt t)⁻¹ ^ 2 = t⁻¹ := by rw [inv_pow, hst2]
              have hexp : (Real.sqrt t * |f (x - z)| - (Real.sqrt t)⁻¹) ^ 2 =
                  t * f (x - z) ^ 2 - 2 * |f (x - z)| + t⁻¹ := by
                calc (Real.sqrt t * |f (x - z)| - (Real.sqrt t)⁻¹) ^ 2
                    = Real.sqrt t ^ 2 * |f (x - z)| ^ 2 -
                        2 * (Real.sqrt t * (Real.sqrt t)⁻¹) * |f (x - z)| + (Real.sqrt t)⁻¹ ^ 2 := by ring
                  _ = t * f (x - z) ^ 2 - 2 * |f (x - z)| + t⁻¹ := by
                      rw [hst2, sq_abs, hst, hst2i]; ring
              linarith
            have hmul : (2 * |f (x - z)|) * rhoScaled η z ≤
                (t * f (x - z) ^ 2 + t⁻¹) * rhoScaled η z :=
              mul_le_mul_of_nonneg_right ham (rhoScaled_nonneg z)
            linarith
        _ = (t * I + t⁻¹) / 2 := by
            rw [integral_div]
            have ha : Integrable (fun z => t * (f (x - z) ^ 2 * rhoScaled η z)) volume :=
              hx.const_mul t
            have hb : Integrable (fun z => t⁻¹ * rhoScaled η z) volume :=
              (rhoScaled_integrable hη).const_mul t⁻¹
            have hsum : (fun z => t * f (x - z) ^ 2 * rhoScaled η z + t⁻¹ * rhoScaled η z) =
                fun z => t * (f (x - z) ^ 2 * rhoScaled η z) + t⁻¹ * rhoScaled η z := by
              ext z; ring
            rw [hsum, integral_add ha hb, integral_const_mul, integral_const_mul,
              rhoScaled_integral hη, mul_one]
    by_cases hI0 : I = 0
    · have habs0 : |∫ z, f (x - z) * rhoScaled η z| = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) (abs_nonneg _)
        have hq := hquad δ⁻¹ (inv_pos.mpr hδ)
        rw [hI0, mul_zero, zero_add, inv_inv] at hq
        linarith
      have hz : ∫ z, f (x - z) * rhoScaled η z = 0 := abs_eq_zero.mp habs0
      change (∫ z, f (x - z) * rhoScaled η z) ^ 2 ≤ I
      rw [hz, hI0]; norm_num
    · have hIpos : 0 < I := lt_of_le_of_ne hInn (Ne.symm hI0)
      have hq := hquad (Real.sqrt I)⁻¹ (inv_pos.mpr (Real.sqrt_pos.mpr hIpos))
      have hsimp : ((Real.sqrt I)⁻¹ * I + ((Real.sqrt I)⁻¹)⁻¹) / 2 = Real.sqrt I := by
        rw [inv_inv]
        have hs : (Real.sqrt I)⁻¹ * I = Real.sqrt I := by
          rw [inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hIpos).ne', Real.mul_self_sqrt hInn]
        rw [hs]; ring
      rw [hsimp] at hq
      have := pow_le_pow_left₀ (abs_nonneg _) hq 2
      rwa [sq_abs, Real.sq_sqrt hInn] at this
  have hmem : MemLp (mollify f η) 2 volume :=
    (memLp_two_iff_integrable_sq hmeas).mpr
      (hsq_int.integral_prod_left.mono' (hmeas.pow 2)
        (hae_cs.mono fun x hx => by rwa [Real.norm_of_nonneg (sq_nonneg _)]))
  refine ⟨hmem, ?_⟩
  have hint_le : ∫ x, (mollify f η x) ^ 2 ≤ ∫ x, f x ^ 2 := by
    calc ∫ x, (mollify f η x) ^ 2
        ≤ ∫ x, ∫ z, f (x - z) ^ 2 * rhoScaled η z :=
          integral_mono_ae hmem.integrable_sq hsq_int.integral_prod_left hae_cs
      _ = ∫ z, ∫ x, f (x - z) ^ 2 * rhoScaled η z := integral_integral_swap hsq_int
      _ = ∫ z, (∫ x, f x ^ 2) * rhoScaled η z := by
          congr 1; ext z
          rw [integral_mul_const, integral_sub_right_eq_self (fun x => f x ^ 2) z]
      _ = (∫ x, f x ^ 2) * ∫ z, rhoScaled η z := integral_const_mul _ _
      _ = ∫ x, f x ^ 2 := by rw [rhoScaled_integral hη, mul_one]
  have hL : ∀ {u : Plane → ℝ}, MemLp u 2 volume →
      eLpNorm u 2 volume = ENNReal.ofReal (Real.sqrt (∫ x, u x ^ 2)) := fun hu => by
    simpa only [Real.norm_eq_abs, sq_abs] using eLpNorm_two_eq_ofReal_sqrt hu
  rw [hL hmem, hL hf]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hint_le)

lemma l2_mollify_close {f : Plane → ℝ} (hf : MemLp f 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η : ℝ, 0 < η → η < η₁ →
      (eLpNorm (fun x => mollify f η x - f x) 2 volume).toReal < ε := by
  have hε4 : ENNReal.ofReal (ε / 4) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
  rcases hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε4 with
    ⟨h, hsupp, hfh, hcont, hmemh⟩
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Plane)).mp hsupp.isCompact.isBounded with
    ⟨R, hR⟩
  let B : Set Plane := Metric.closedBall (0 : Plane) (max R 0 + 2)
  have hBvol : volume B < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  let vB : ℝ := (volume B).toReal
  let κ : ℝ := ε / (4 * (Real.sqrt vB + 1))
  rcases Metric.uniformContinuous_iff.mp
    (hsupp.uniformContinuous_of_continuous hcont) κ (by positivity) with ⟨δ₀, hδ₀, hδh⟩
  refine ⟨min 1 δ₀, lt_min one_pos hδ₀, fun η hη0 hη1 => ?_⟩
  have hη_one : η < 1 := lt_of_lt_of_le hη1 (min_le_left _ _)
  have hη_δ : η < δ₀ := lt_of_lt_of_le hη1 (min_le_right _ _)
  have hlin_ae : (fun x => mollify f η x - mollify h η x) =ᵐ[volume] mollify (f - h) η := by
    have hh_int : ∀ x, Integrable (fun y => h y * rhoScaled η (x - y)) volume := fun x =>
      (hcont.mul (rhoScaled_contDiff.continuous.comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hsupp.mul_right
    have hprod : Integrable (fun p : Plane × Plane =>
        (f p.2 - h p.2) ^ 2 * rhoScaled η (p.1 - p.2)) (volume.prod volume) := by
      have hm : AEStronglyMeasurable (fun p : Plane × Plane =>
          (f p.2 - h p.2) ^ 2 * rhoScaled η (p.1 - p.2)) (volume.prod volume) :=
        (((hf.sub hmemh).1.comp_snd).pow 2).mul
          (rhoScaled_contDiff.continuous.comp
            (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      rw [integrable_prod_iff' hm]
      refine ⟨Filter.Eventually.of_forall fun y =>
        ((rhoScaled_integrable hη0).comp_sub_right y).const_mul ((f y - h y) ^ 2), ?_⟩
      have heq_y : (fun y => ∫ x, ‖(f y - h y) ^ 2 * rhoScaled η (x - y)‖) =
          fun y => (f y - h y) ^ 2 := by
        ext y
        simp_rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (rhoScaled_nonneg _)]
        rw [integral_const_mul, integral_sub_right_eq_self (rhoScaled η) y,
          rhoScaled_integral hη0, mul_one]
      rw [heq_y]; exact (hf.sub hmemh).integrable_sq
    filter_upwards [hprod.prod_right_ae] with x hx
    have hdom : Integrable (fun y => ((f y - h y) ^ 2 + 1) * rhoScaled η (x - y)) volume := by
      simp_rw [add_mul, one_mul]
      exact hx.add ((rhoScaled_integrable hη0).comp_sub_left x)
    have h1 : Integrable (fun y => (f y - h y) * rhoScaled η (x - y)) volume :=
      hdom.mono' ((hf.sub hmemh).1.mul (rhoScaled_contDiff.continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_of_nonneg (rhoScaled_nonneg _), Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (rhoScaled_nonneg _)
          nlinarith [sq_nonneg (|f y - h y| - 1), sq_abs (f y - h y)])
    have h2 : Integrable (fun y => f y * rhoScaled η (x - y)) volume :=
      (h1.add (hh_int x)).congr (Filter.Eventually.of_forall fun y => by dsimp; ring)
    simp only [mollify, Pi.sub_apply, sub_mul]
    exact (integral_sub h2 (hh_int x)).symm
  have hm_diff : eLpNorm (fun x => mollify f η x - mollify h η x) 2 volume ≤
      ENNReal.ofReal (ε / 4) := by
    rw [eLpNorm_congr_ae hlin_ae]
    exact ((mollify_memLp_and_le (hf.sub hmemh) hη0).2).trans hfh
  have hh_moll : eLpNorm (fun x => mollify h η x - h x) 2 volume ≤
      ENNReal.ofReal (ε / 4) := by
    have hpt : ∀ x, |mollify h η x - h x| ≤ κ := by
      intro x
      rw [mollify_eq_sub]
      have h1 : h x = ∫ z : Plane, h x * rhoScaled η z := by
        rw [integral_const_mul, rhoScaled_integral hη0, mul_one]
      have hint1 : Integrable (fun z => h (x - z) * rhoScaled η z) volume :=
        ((hcont.comp (continuous_const.sub continuous_id)).mul
          rhoScaled_contDiff.continuous).integrable_of_hasCompactSupport
          (rhoScaled_hasCompactSupport hη0).mul_left
      have hint2 : Integrable (fun z => h x * rhoScaled η z) volume :=
        (rhoScaled_integrable hη0).const_mul (h x)
      rw [h1, ← integral_sub hint1 hint2]
      calc |∫ z, (h (x - z) * rhoScaled η z - h x * rhoScaled η z)|
          ≤ ∫ z, ‖(h (x - z) - h x) * rhoScaled η z‖ := by
            simp_rw [← sub_mul]; exact Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
        _ ≤ ∫ z, κ * rhoScaled η z := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              ((rhoScaled_integrable hη0).const_mul κ) (Filter.Eventually.of_forall fun z => ?_)
            by_cases hz : ‖z‖ < η
            · have hd : dist (x - z) x < δ₀ := by simpa [dist_eq_norm] using hz.trans hη_δ
              calc ‖(h (x - z) - h x) * rhoScaled η z‖
                  = ‖h (x - z) - h x‖ * rhoScaled η z := by
                    rw [norm_mul, Real.norm_of_nonneg (rhoScaled_nonneg z)]
                _ ≤ κ * rhoScaled η z := mul_le_mul_of_nonneg_right (hδh hd).le (rhoScaled_nonneg z)
            · push Not at hz
              change ‖(h (x - z) - h x) * rhoScaled η z‖ ≤ κ * rhoScaled η z
              rw [rhoScaled_eq_zero hη0 hz, mul_zero, mul_zero, norm_zero]
        _ = κ := by rw [integral_const_mul, rhoScaled_integral hη0, mul_one]
    have hvan : ∀ x ∉ B, mollify h η x - h x = 0 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx; push Not at hx
      have hxR : R < ‖x‖ := by linarith [le_max_left R 0]
      have hhx : h x = 0 := Function.notMem_support.mp fun hs => by
        have := hR (subset_tsupport h hs)
        rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
      have hmx : mollify h η x = 0 := by
        rw [mollify_eq_sub]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hz : ‖z‖ < η
        · have hxz : R < ‖x - z‖ := by
            have := norm_sub_le x z
            have := norm_add_le (x - z) z
            rw [sub_add_cancel] at this
            linarith [le_max_left R 0]
          have : h (x - z) = 0 := Function.notMem_support.mp fun hs => by
            have := hR (subset_tsupport h hs)
            rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
          simp [this]
        · push Not at hz; simp [rhoScaled_eq_zero hη0 hz]
      simp [hhx, hmx]
    have hres : eLpNorm (fun x => mollify h η x - h x) 2 volume =
        eLpNorm (fun x => mollify h η x - h x) 2 (volume.restrict B) := by
      symm; rw [← eLpNorm_indicator_eq_eLpNorm_restrict Metric.isClosed_closedBall.measurableSet]
      congr 1; ext x
      by_cases hx : x ∈ B
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx, hvan x hx]
    rw [hres]
    calc eLpNorm (fun x => mollify h η x - h x) 2 (volume.restrict B)
        ≤ volume.restrict B Set.univ ^ (2 : ENNReal).toReal⁻¹ * ENNReal.ofReal κ :=
          eLpNorm_le_of_ae_bound (Filter.Eventually.of_forall fun x => by
            simpa [Real.norm_eq_abs] using hpt x)
      _ = ENNReal.ofReal (Real.sqrt vB * κ) := by
          have hvBeq : volume.restrict B Set.univ = ENNReal.ofReal vB := by
            rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal hBvol.ne]
          rw [hvBeq, ENNReal.toReal_ofNat,
            ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
            ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ ≤ ENNReal.ofReal (ε / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp [κ]
          have : Real.sqrt vB / (Real.sqrt vB + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Real.sqrt_nonneg vB]) (by positivity)
          calc Real.sqrt vB * (ε / (4 * (Real.sqrt vB + 1)))
              = (ε / 4) * (Real.sqrt vB / (Real.sqrt vB + 1)) := by
                have hpos : Real.sqrt vB + 1 ≠ 0 := by positivity
                field_simp [hpos]
            _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left this (by linarith)
            _ = ε / 4 := mul_one _
  have hm1 := (mollify_memLp_and_le hf hη0).1.sub (mollify_memLp_and_le hmemh hη0).1
  have hm2 := (mollify_memLp_and_le hmemh hη0).1.sub hmemh
  have hm3 := hmemh.sub hf
  have hhf : eLpNorm (h - f) 2 volume = eLpNorm (f - h) 2 volume := by
    rw [show h - f = -(f - h) by ext x; simp, eLpNorm_neg]
  have htri : eLpNorm (fun x => mollify f η x - f x) 2 volume ≤ ENNReal.ofReal (3 * ε / 4) := by
    have hdec : (fun x => mollify f η x - f x) =
        (fun x => (mollify f η x - mollify h η x) + (mollify h η x - h x)) + (h - f) := by
      ext x; simp
    have htA : eLpNorm (fun x => (mollify f η x - mollify h η x) + (mollify h η x - h x)) 2 volume ≤
        eLpNorm (fun x => mollify f η x - mollify h η x) 2 volume +
        eLpNorm (fun x => mollify h η x - h x) 2 volume :=
      eLpNorm_add_le hm1.1 hm2.1 (by norm_num)
    have htB : eLpNorm ((fun x => (mollify f η x - mollify h η x) + (mollify h η x - h x)) + (h - f)) 2 volume ≤
        eLpNorm (fun x => (mollify f η x - mollify h η x) + (mollify h η x - h x)) 2 volume +
        eLpNorm (h - f) 2 volume :=
      eLpNorm_add_le (hm1.1.add hm2.1) hm3.1 (by norm_num)
    rw [hdec]
    calc eLpNorm ((fun x => (mollify f η x - mollify h η x) + (mollify h η x - h x)) + (h - f)) 2 volume
        ≤ (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) + ENNReal.ofReal (ε / 4) :=
          htB.trans (add_le_add (htA.trans (add_le_add hm_diff hh_moll)) (hhf.symm ▸ hfh))
      _ = ENNReal.ofReal (3 * ε / 4) := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1; ring
  have hle : (eLpNorm (fun x => mollify f η x - f x) 2 volume).toReal ≤ 3 * ε / 4 := by
    rw [← ENNReal.toReal_ofReal (by linarith : 0 ≤ 3 * ε / 4)]
    exact (ENNReal.toReal_le_toReal (lt_of_le_of_lt htri ENNReal.ofReal_lt_top).ne
      ENNReal.ofReal_ne_top).mpr htri
  linarith

/-! ### Section 4: Fourier H^s(ℝ²) dilation and mollification convergence -/

noncomputable def dilateHat (x₀ : Plane) (lam : ℝ) (Uhat : Plane → ℂ) (ξ : Plane) : ℂ :=
  ((lam⁻¹ ^ 3 : ℝ) : ℂ) * ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ (lam⁻¹ • ξ))) *
    Uhat (lam⁻¹ • ξ)

lemma dilateHat_integrable {s : ℝ} (x₀ : Plane) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1)
    {Uhat : Plane → ℂ} (hmeas : AEStronglyMeasurable Uhat volume)
    (hint : Integrable (fun ξ : Plane => besselWeight s ξ * ‖Uhat ξ‖ ^ 2) volume)
    (hs : s ≤ 0) :
    AEStronglyMeasurable (dilateHat x₀ lam Uhat) volume ∧
      Integrable (fun ξ : Plane => besselWeight s ξ * ‖dilateHat x₀ lam Uhat ξ‖ ^ 2) volume := by
  have hmU : AEStronglyMeasurable (fun ξ => Uhat (lam⁻¹ • ξ)) volume := by
    have : (fun ξ : Plane => Uhat (lam⁻¹ • ξ)) = fun ξ => Uhat (dilate 0 lam⁻¹ ξ) := by
      ext ξ; simp [dilate]
    rw [this]
    exact hmeas.comp_quasiMeasurePreserving
      ⟨(contDiff_dilate 0 lam⁻¹ (n := 0)).continuous.measurable, by
        rw [map_dilate_volume 0 (inv_pos.mpr h0)]; exact Measure.smul_absolutelyContinuous⟩
  have hm : AEStronglyMeasurable (dilateHat x₀ lam Uhat) volume := by
    refine ((continuous_const.mul (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.mul (continuous_const.inner (continuous_id.const_smul lam⁻¹)))))).aestronglyMeasurable).mul hmU
  refine ⟨hm, ?_⟩
  have hcomp : Integrable (fun ξ => besselWeight s (lam⁻¹ • ξ) * ‖Uhat (lam⁻¹ • ξ)‖ ^ 2) volume := by
    have := integrable_comp_dilate 0 (inv_pos.mpr h0) hint
    simpa [dilate] using this
  have hrat : ∀ ξ : Plane, besselWeight s ξ ≤ lam ^ (2 * s) * besselWeight s (lam⁻¹ • ξ) := by
    intro ξ
    have hbase : 1 + (2 * Real.pi * ‖lam⁻¹ • ξ‖) ^ 2 ≤
        lam⁻¹ ^ 2 * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h0).le]
      have : 1 ≤ lam⁻¹ ^ 2 := by
        have : 1 ≤ lam⁻¹ := one_le_inv₀ h0 |>.mpr h1
        nlinarith
      nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖)]
    have hrp : (lam⁻¹ ^ 2 * (1 + (2 * Real.pi * ‖ξ‖) ^ 2)) ^ s ≤
        (1 + (2 * Real.pi * ‖lam⁻¹ • ξ‖) ^ 2) ^ s :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hbase hs
    rw [Real.mul_rpow (by positivity) (by positivity)] at hrp
    have hpow : (lam⁻¹ ^ 2) ^ s = lam ^ (-2 * s) := by
      rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul h0.le, ← Real.rpow_neg h0.le]
      congr 1; push_cast; ring
    rw [hpow] at hrp
    have hpos : 0 < lam ^ (2 * s) := Real.rpow_pos_of_pos h0 _
    have hmul := mul_le_mul_of_nonneg_left hrp hpos.le
    have hcancel : lam ^ (2 * s) * (lam ^ (-2 * s) * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ s) =
        besselWeight s ξ := by
      rw [← mul_assoc, ← Real.rpow_add h0]; simp [besselWeight]
    rwa [hcancel] at hmul
  refine (hcomp.const_mul (lam⁻¹ ^ 6 * lam ^ (2 * s))).mono'
    ((besselWeight_continuous s).aestronglyMeasurable.mul (hm.norm.pow 2))
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (besselWeight_pos s ξ).le (sq_nonneg _))]
  have hnorm : ‖dilateHat x₀ lam Uhat ξ‖ ^ 2 = lam⁻¹ ^ 6 * ‖Uhat (lam⁻¹ • ξ)‖ ^ 2 := by
    simp only [dilateHat, norm_mul, norm_fourierChar_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ lam⁻¹ ^ 3)]
    ring
  rw [hnorm]
  calc besselWeight s ξ * (lam⁻¹ ^ 6 * ‖Uhat (lam⁻¹ • ξ)‖ ^ 2)
      ≤ (lam ^ (2 * s) * besselWeight s (lam⁻¹ • ξ)) * (lam⁻¹ ^ 6 * ‖Uhat (lam⁻¹ • ξ)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hrat ξ) (by positivity)
    _ = lam⁻¹ ^ 6 * lam ^ (2 * s) * (besselWeight s (lam⁻¹ • ξ) * ‖Uhat (lam⁻¹ • ξ)‖ ^ 2) := by
        ring

lemma hs_dilate_tendsto {s : ℝ} (hs : s ≤ 0) (x₀ : Plane) {Uhat : Plane → ℂ}
    (hmeas : AEStronglyMeasurable Uhat volume)
    (hint : Integrable (fun ξ : Plane => besselWeight s ξ * ‖Uhat ξ‖ ^ 2) volume) :
    Tendsto (fun lam : ℝ =>
      ∫ ξ : Plane, besselWeight s ξ * ‖dilateHat x₀ lam Uhat ξ - Uhat ξ‖ ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  let w : Plane → ℂ := fun ξ => (besselWeight (s / 2) ξ : ℂ) * Uhat ξ
  have hw_meas : AEStronglyMeasurable w volume :=
    (Complex.continuous_ofReal.comp (besselWeight_continuous (s / 2))).aestronglyMeasurable.mul hmeas
  have hw_sq : ∀ ξ, ‖w ξ‖ ^ 2 = besselWeight s ξ * ‖Uhat ξ‖ ^ 2 := by
    intro ξ
    simp only [w, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (besselWeight_pos (s / 2) ξ).le, mul_pow]
    congr 1
    rw [sq, ← besselWeight_add, add_halves]
  have hw_lp : MemLp w 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hw_meas).mpr ?_
    simpa only [hw_sq] using hint
  let mult : ℝ → Plane → ℂ := fun lam ξ =>
    ((lam⁻¹ ^ 3 * (besselWeight (s / 2) ξ / besselWeight (s / 2) (lam⁻¹ • ξ)) : ℝ) : ℂ) *
      ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ (lam⁻¹ • ξ)))
  let C : ℝ := 8 * (2 : ℝ) ^ (-s)
  have hmult_bd : ∀ {lam : ℝ}, 1 / 2 < lam → lam < 1 → ∀ ξ : Plane, ‖mult lam ξ‖ ≤ C := by
    intro lam hhalf h1 ξ
    have h0 : 0 < lam := by linarith
    have hnn_m : 0 ≤ lam⁻¹ ^ 3 * (besselWeight (s / 2) ξ / besselWeight (s / 2) (lam⁻¹ • ξ)) :=
      mul_nonneg (pow_nonneg (inv_pos.mpr h0).le 3)
        (div_nonneg (besselWeight_pos _ _).le (besselWeight_pos _ _).le)
    dsimp only [mult]
    rw [norm_mul, norm_fourierChar_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn_m]
    have hlam_inv : lam⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num : (0 : ℝ) < 2) (by linarith)
    have hbase : 1 + (2 * Real.pi * ‖lam⁻¹ • ξ‖) ^ 2 ≤
        lam⁻¹ ^ 2 * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h0).le]
      have : 1 ≤ lam⁻¹ := (one_le_inv₀ h0).mpr h1.le
      nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖)]
    have hrat : besselWeight (s / 2) ξ / besselWeight (s / 2) (lam⁻¹ • ξ) ≤ (2 : ℝ) ^ (-s) := by
      rw [div_eq_mul_inv, show (besselWeight (s / 2) (lam⁻¹ • ξ))⁻¹ =
        (1 + (2 * Real.pi * ‖lam⁻¹ • ξ‖) ^ 2) ^ (-(s / 2)) by
          dsimp [besselWeight]; rw [Real.rpow_neg (by positivity)]]
      have hle : (1 + (2 * Real.pi * ‖lam⁻¹ • ξ‖) ^ 2) ^ (-(s / 2)) ≤
          (lam⁻¹ ^ 2 * (1 + (2 * Real.pi * ‖ξ‖) ^ 2)) ^ (-(s / 2)) :=
        Real.rpow_le_rpow (by positivity) hbase (by linarith)
      calc besselWeight (s / 2) ξ * (1 + (2 * Real.pi * ‖lam⁻¹ • ξ‖) ^ 2) ^ (-(s / 2))
          ≤ besselWeight (s / 2) ξ *
              ((lam⁻¹ ^ 2) ^ (-(s / 2)) * (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (-(s / 2))) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_left hle (besselWeight_pos _ _).le
        _ = (lam⁻¹ ^ 2) ^ (-(s / 2)) := by
            dsimp [besselWeight]
            rw [mul_left_comm, ← Real.rpow_add (by positivity), add_neg_cancel,
              Real.rpow_zero, mul_one]
        _ = (lam⁻¹) ^ (-s) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr h0).le]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow (inv_pos.mpr h0).le hlam_inv (by linarith)
    calc lam⁻¹ ^ 3 * (besselWeight (s / 2) ξ / besselWeight (s / 2) (lam⁻¹ • ξ))
        ≤ 2 ^ 3 * (2 : ℝ) ^ (-s) :=
          mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr h0).le hlam_inv 3) hrat
            (div_nonneg (besselWeight_pos _ _).le (besselWeight_pos _ _).le) (by norm_num)
      _ = C := by dsimp [C]; norm_num
  have ht1 : Tendsto (fun lam : ℝ => ∫ ξ : Plane, ‖w (lam⁻¹ • ξ) - w ξ‖ ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hbase := l2_dilate_tendsto_complex 0 hw_lp
    have hlim : Tendsto (fun lam : ℝ => lam ^ 2 *
        ∫ ζ : Plane, ‖w (dilate 0 lam ζ) - w ζ‖ ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_id.pow 2).mono_left nhdsWithin_le_nhds).mul hbase
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with lam hlam
    have hch := integral_comp_dilate 0 hlam.1 (fun ξ => ‖w (lam⁻¹ • ξ) - w ξ‖ ^ 2)
    simp only [smul_eq_mul] at hch
    have hrew : (∫ ζ : Plane, ‖w (dilate 0 lam ζ) - w ζ‖ ^ 2) =
        ∫ ζ : Plane, ‖w (lam⁻¹ • dilate 0 lam ζ) - w (dilate 0 lam ζ)‖ ^ 2 := by
      congr 1; ext ζ; rw [norm_sub_rev]
      simp [dilate, smul_smul, inv_mul_cancel₀ hlam.1.ne']
    have hci : lam⁻¹ ^ 2 * lam⁻¹ ^ 2 = lam⁻¹ ^ 4 := by ring
    clear hci hch
    have hch2 := integral_comp_dilate 0 (inv_pos.mpr hlam.1)
      (fun ζ => ‖w (dilate 0 lam ζ) - w ζ‖ ^ 2)
    simp only [inv_inv, smul_eq_mul] at hch2
    clear hrew
    rw [← hch2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change ‖w (dilate 0 lam (dilate 0 lam⁻¹ ξ)) - w (dilate 0 lam⁻¹ ξ)‖ ^ 2 =
      ‖w (lam⁻¹ • ξ) - w ξ‖ ^ 2
    rw [norm_sub_rev]
    simp [dilate, smul_smul, mul_inv_cancel₀ hlam.1.ne']
  have ht2 : Tendsto (fun lam : ℝ => ∫ ξ : Plane, ‖mult lam ξ - 1‖ ^ 2 * ‖w ξ‖ ^ 2)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hdom : Integrable (fun ξ : Plane => (C + 1) ^ 2 * ‖w ξ‖ ^ 2) volume :=
      ((memLp_two_iff_integrable_sq_norm hw_meas).mp hw_lp).const_mul _
    simpa only [integral_zero] using MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (F := fun (lam : ℝ) (ξ : Plane) => ‖mult lam ξ - 1‖ ^ 2 * ‖w ξ‖ ^ 2)
      (f := fun _ : Plane => (0 : ℝ))
      (bound := fun ξ => (C + 1) ^ 2 * ‖w ξ‖ ^ 2)
      (by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with lam hlam
        have hmc : Continuous (mult lam) :=
          (Complex.continuous_ofReal.comp (continuous_const.mul
            ((besselWeight_continuous (s / 2)).div
              ((besselWeight_continuous (s / 2)).comp (continuous_id.const_smul lam⁻¹))
              fun ξ => (besselWeight_pos _ _).ne'))).mul
            (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
              (continuous_const.mul (continuous_const.inner (continuous_id.const_smul lam⁻¹)))))
        exact ((hmc.sub continuous_const).norm.pow 2).aestronglyMeasurable.mul
          (hw_meas.norm.pow 2))
      (by
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with lam hlam
        refine Filter.Eventually.of_forall fun ξ => ?_
        change |‖mult lam ξ - 1‖ ^ 2 * ‖w ξ‖ ^ 2| ≤ _
        rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
        exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hmult_bd hlam.1 hlam.2 ξ]))
      hdom
      (Filter.Eventually.of_forall fun ξ => by
        have hcm : Tendsto (fun lam : ℝ => mult lam ξ) (𝓝[<] 1) (𝓝 1) := by
          have hc1 : Tendsto (fun lam : ℝ => lam⁻¹ ^ 3 *
              (besselWeight (s / 2) ξ / besselWeight (s / 2) (lam⁻¹ • ξ))) (𝓝[<] 1) (𝓝 1) := by
            have h1 : Tendsto (fun lam : ℝ => lam⁻¹) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
              simpa using tendsto_inv₀ (one_ne_zero' ℝ)
            have hsm1 : Tendsto (fun lam : ℝ => lam⁻¹ • ξ) (𝓝 (1 : ℝ)) (𝓝 ξ) := by
              simpa using h1.smul_const ξ
            have h2 : Tendsto (fun lam : ℝ => besselWeight (s / 2) (lam⁻¹ • ξ)) (𝓝 (1 : ℝ))
                (𝓝 (besselWeight (s / 2) ξ)) :=
              ((besselWeight_continuous (s / 2)).tendsto ξ).comp hsm1
            have h3 := (h1.pow 3).mul ((tendsto_const_nhds (x := besselWeight (s / 2) ξ)).div h2 (besselWeight_pos _ _).ne')
            simpa [div_self (besselWeight_pos (s / 2) ξ).ne'] using
              h3.mono_left nhdsWithin_le_nhds
          have hc2 : Tendsto (fun lam : ℝ =>
              (↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ (lam⁻¹ • ξ))) : ℂ))
              (𝓝[<] 1) (𝓝 1) := by
            have harg : Tendsto (fun lam : ℝ => (1 - lam) * inner ℝ x₀ (lam⁻¹ • ξ))
                (𝓝 1) (𝓝 0) := by
              have hsub : Tendsto (fun lam : ℝ => (1 : ℝ) - lam) (𝓝 (1 : ℝ)) (𝓝 (0 : ℝ)) := by
                have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
                simpa using this
              have hsm1 : Tendsto (fun lam : ℝ => lam⁻¹ • ξ) (𝓝 (1 : ℝ)) (𝓝 ξ) := by
                simpa using (tendsto_inv₀ (one_ne_zero' ℝ)).smul_const ξ
              have hin : Tendsto (fun lam : ℝ => inner ℝ x₀ (lam⁻¹ • ξ)) (𝓝 (1 : ℝ))
                  (𝓝 (inner ℝ x₀ ξ)) := tendsto_const_nhds.inner hsm1
              simpa using hsub.mul hin
            have hfc : Continuous (fun t : ℝ => (Real.fourierChar t : ℂ)) :=
              continuous_subtype_val.comp Real.continuous_fourierChar
            have h1 : Tendsto (fun lam : ℝ =>
                (Real.fourierChar ((1 - lam) * inner ℝ x₀ (lam⁻¹ • ξ)) : ℂ))
                (𝓝[<] 1) (𝓝 (Real.fourierChar 0 : ℂ)) :=
              (hfc.tendsto (0 : ℝ)).comp (harg.mono_left nhdsWithin_le_nhds)
            rwa [AddChar.map_zero_eq_one, Circle.coe_one] at h1
          have h1c : Tendsto (fun lam : ℝ => ((lam⁻¹ ^ 3 *
              (besselWeight (s / 2) ξ / besselWeight (s / 2) (lam⁻¹ • ξ)) : ℝ) : ℂ))
              (𝓝[<] 1) (𝓝 1) :=
            (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hc1
          simpa only [mul_one] using h1c.mul hc2
        have hcm0 : Tendsto (fun lam : ℝ => ‖mult lam ξ - 1‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
          have := (hcm.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm.pow 2
          simpa using this
        have hcm1 := hcm0.mul_const (‖w ξ‖ ^ 2)
        simpa using hcm1)
  have hupper : Tendsto (fun lam : ℝ =>
      2 * C ^ 2 * (∫ ξ : Plane, ‖w (lam⁻¹ • ξ) - w ξ‖ ^ 2) +
      2 * ∫ ξ : Plane, ‖mult lam ξ - 1‖ ^ 2 * ‖w ξ‖ ^ 2) (𝓝[<] 1) (𝓝 0) := by
    simpa using (ht1.const_mul (2 * C ^ 2)).add (ht2.const_mul 2)
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with lam hlam
  have h0 : 0 < lam := by linarith [hlam.1]
  rw [Real.norm_of_nonneg (integral_nonneg fun ξ =>
    mul_nonneg (besselWeight_pos s ξ).le (sq_nonneg _))]
  have hint1 : Integrable (fun ξ : Plane => ‖w (lam⁻¹ • ξ) - w ξ‖ ^ 2) volume := by
    have hwd : MemLp (fun ξ => w (lam⁻¹ • ξ)) 2 volume := by
      simpa [dilate] using memLp_comp_dilate 0 (inv_pos.mpr h0) hw_lp
    exact (memLp_two_iff_integrable_sq_norm (hwd.1.sub hw_lp.1)).mp (hwd.sub hw_lp)
  have hint2 : Integrable (fun ξ : Plane => ‖mult lam ξ - 1‖ ^ 2 * ‖w ξ‖ ^ 2) volume := by
    have hmc : Continuous (mult lam) :=
      (Complex.continuous_ofReal.comp (continuous_const.mul
        ((besselWeight_continuous (s / 2)).div
          ((besselWeight_continuous (s / 2)).comp (continuous_id.const_smul lam⁻¹))
          fun ξ => (besselWeight_pos _ _).ne'))).mul
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.mul (continuous_const.inner (continuous_id.const_smul lam⁻¹)))))
    refine (((memLp_two_iff_integrable_sq_norm hw_meas).mp hw_lp).const_mul ((C + 1) ^ 2)).mono'
      (((hmc.sub continuous_const).norm.pow 2).aestronglyMeasurable.mul (hw_meas.norm.pow 2))
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
        exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [hmult_bd hlam.1 hlam.2 ξ]))
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hint1.const_mul _) (hint2.const_mul _)]
  refine integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun ξ => mul_nonneg (besselWeight_pos s ξ).le (sq_nonneg _))
    ((hint1.const_mul _).add (hint2.const_mul _)) (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  have hid : (besselWeight (s / 2) ξ : ℂ) * (dilateHat x₀ lam Uhat ξ - Uhat ξ) =
      mult lam ξ * (w (lam⁻¹ • ξ) - w ξ) + (mult lam ξ - 1) * w ξ := by
    have hne : (besselWeight (s / 2) (lam⁻¹ • ξ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (besselWeight_pos _ _).ne'
    simp only [mult, w, dilateHat, Complex.ofReal_mul, Complex.ofReal_div]
    field_simp [hne]
    ring
  have hlhs : besselWeight s ξ * ‖dilateHat x₀ lam Uhat ξ - Uhat ξ‖ ^ 2 =
      ‖mult lam ξ * (w (lam⁻¹ • ξ) - w ξ) + (mult lam ξ - 1) * w ξ‖ ^ 2 := by
    rw [← hid, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (besselWeight_pos (s / 2) ξ).le, mul_pow]
    congr 1; rw [sq, ← besselWeight_add, add_halves]
  rw [hlhs]
  have h1 := norm_add_le (mult lam ξ * (w (lam⁻¹ • ξ) - w ξ)) ((mult lam ξ - 1) * w ξ)
  have h2 : ‖mult lam ξ * (w (lam⁻¹ • ξ) - w ξ)‖ ≤ C * ‖w (lam⁻¹ • ξ) - w ξ‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hmult_bd hlam.1 hlam.2 ξ) (norm_nonneg _)
  have h3 : ‖(mult lam ξ - 1) * w ξ‖ = ‖mult lam ξ - 1‖ * ‖w ξ‖ := norm_mul _ _
  have ha := ‖mult lam ξ * (w (lam⁻¹ • ξ) - w ξ)‖
  have hsq2 : (C * ‖w (lam⁻¹ • ξ) - w ξ‖ + ‖mult lam ξ - 1‖ * ‖w ξ‖) ^ 2 ≤
      2 * C ^ 2 * ‖w (lam⁻¹ • ξ) - w ξ‖ ^ 2 + 2 * (‖mult lam ξ - 1‖ ^ 2 * ‖w ξ‖ ^ 2) := by
    nlinarith [sq_nonneg (C * ‖w (lam⁻¹ • ξ) - w ξ‖ - ‖mult lam ξ - 1‖ * ‖w ξ‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) (h1.trans (by linarith)) 2).trans hsq2

lemma hs_mollify_tendsto {s : ℝ} {H : Plane → ℂ} (hmeas : AEStronglyMeasurable H volume)
    (hint : Integrable (fun ξ : Plane => besselWeight s ξ * ‖H ξ‖ ^ 2) volume) :
    Tendsto (fun η : ℝ =>
      ∫ ξ : Plane, besselWeight s ξ * ‖H ξ * rhoHat (η • ξ) - H ξ‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpt : ∀ (η : ℝ) (ξ : Plane),
      ‖besselWeight s ξ * ‖H ξ * rhoHat (η • ξ) - H ξ‖ ^ 2‖ ≤
        4 * (besselWeight s ξ * ‖H ξ‖ ^ 2) := by
    intro η ξ
    rw [Real.norm_of_nonneg (mul_nonneg (besselWeight_pos s ξ).le (sq_nonneg _))]
    have hfac : ‖H ξ * rhoHat (η • ξ) - H ξ‖ = ‖H ξ‖ * ‖rhoHat (η • ξ) - 1‖ := by
      rw [← norm_mul]; congr 1; ring
    have hle2 : ‖rhoHat (η • ξ) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith [rhoHat_norm_le_one (η • ξ)])
    have hsq4 : ‖rhoHat (η • ξ) - 1‖ ^ 2 ≤ 4 := by
      calc ‖rhoHat (η • ξ) - 1‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle2 2
        _ = 4 := by norm_num
    rw [hfac, mul_pow]
    calc besselWeight s ξ * (‖H ξ‖ ^ 2 * ‖rhoHat (η • ξ) - 1‖ ^ 2)
        ≤ besselWeight s ξ * (‖H ξ‖ ^ 2 * 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq4 (sq_nonneg _))
            (besselWeight_pos s ξ).le
      _ = 4 * (besselWeight s ξ * ‖H ξ‖ ^ 2) := by ring
  have hlim := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun (η : ℝ) (ξ : Plane) => besselWeight s ξ * ‖H ξ * rhoHat (η • ξ) - H ξ‖ ^ 2)
    (bound := fun ξ => 4 * (besselWeight s ξ * ‖H ξ‖ ^ 2))
    (Filter.Eventually.of_forall fun η =>
      (besselWeight_continuous s).aestronglyMeasurable.mul
        (((hmeas.mul (rhoHat.continuous.comp (continuous_id.const_smul η)).aestronglyMeasurable).sub
          hmeas).norm.pow 2))
    (Filter.Eventually.of_forall fun η => Filter.Eventually.of_forall (hpt η))
    (hint.const_mul 4)
    (Filter.Eventually.of_forall fun ξ => by
      have hc : Tendsto (fun η : ℝ => rhoHat (η • ξ)) (𝓝[>] 0) (𝓝 1) := by
        rw [← rhoHat_zero]
        have hsm : Tendsto (fun η : ℝ => η • ξ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : Plane)) := by
          have h0 : Tendsto (fun η : ℝ => η • ξ) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) • ξ)) :=
            (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const ξ
          rw [zero_smul] at h0; exact h0.mono_left nhdsWithin_le_nhds
        exact (rhoHat.continuous.tendsto 0).comp hsm
      have hsub : Tendsto (fun η : ℝ => H ξ * rhoHat (η • ξ) - H ξ) (𝓝[>] 0) (𝓝 0) := by
        have := (hc.const_mul (H ξ)).sub (tendsto_const_nhds (x := H ξ))
        simpa using this
      simpa using (hsub.norm.pow 2).const_mul (besselWeight s ξ))
  simpa using hlim

/-! ### Section 5: Smooth Fourier synthesis, regularized field, and weak divergence -/

lemma rapid_decay_mul_rhoHat {s : ℝ} {H : Plane → ℂ} (hmeas : AEStronglyMeasurable H volume)
    (hint : Integrable (fun ξ : Plane => besselWeight s ξ * ‖H ξ‖ ^ 2) volume)
    {η : ℝ} (hη : 0 < η) (k : ℕ) :
    Integrable (fun ξ : Plane => ‖H ξ * rhoHat (η • ξ)‖ * ‖ξ‖ ^ k) volume := by
  let g₁ : Plane → ℝ := fun ξ => besselWeight (s / 2) ξ * ‖H ξ‖
  let g₂ : Plane → ℝ := fun ξ => besselWeight (-(s / 2)) ξ * ‖rhoHat (η • ξ)‖ * ‖ξ‖ ^ k
  have hg₁ : MemLp g₁ 2 volume := by
    refine (memLp_two_iff_integrable_sq
      ((besselWeight_continuous (s / 2)).aestronglyMeasurable.mul hmeas.norm)).mpr ?_
    refine hint.congr (Filter.Eventually.of_forall fun ξ => ?_)
    change besselWeight s ξ * ‖H ξ‖ ^ 2 = (besselWeight (s / 2) ξ * ‖H ξ‖) ^ 2
    rw [mul_pow, sq (besselWeight (s / 2) ξ), ← besselWeight_add, add_halves]
  have hg₂ : MemLp g₂ 2 volume := by
    obtain ⟨N, hN⟩ : ∃ N : ℕ, -(s / 2) ≤ (N : ℝ) := exists_nat_ge (-(s / 2))
    let M : ℕ := k + 2 * N
    have hrh_int : Integrable (fun ζ : Plane => (1 + ‖ζ‖ ^ M) ^ 2 * ‖rhoHat ζ‖ ^ 2) volume := by
      have h1 : Integrable (fun ζ : Plane => ‖rhoHat ζ‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm rhoHat.continuous.aestronglyMeasurable).mp (rhoHat.memLp 2 volume)
      have h2 : Integrable (fun ζ : Plane => ‖ζ‖ ^ (2 * M) * ‖rhoHat ζ‖ ^ 2) volume := by
        rcases rhoHat.toBoundedContinuousFunction.isBounded_range.exists_norm_le with ⟨B, hB⟩
        have hB0 : 0 ≤ max B 0 := le_max_right _ _
        refine ((rhoHat.integrable_pow_mul volume (2 * M)).mul_const (max B 0)).mono'
          (((continuous_norm.pow (2 * M)).mul (rhoHat.continuous.norm.pow 2)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun ζ => by
            rw [Real.norm_of_nonneg (by positivity), sq, ← mul_assoc]
            exact mul_le_mul_of_nonneg_left ((hB _ ⟨ζ, rfl⟩).trans (le_max_left _ _))
              (by positivity))
      refine ((h1.add h2).const_mul 2).mono'
        ((((continuous_const.add (continuous_norm.pow M)).pow 2).mul
          (rhoHat.continuous.norm.pow 2)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ζ => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          have hle : (1 + ‖ζ‖ ^ M) ^ 2 ≤ 2 * (1 + ‖ζ‖ ^ (2 * M)) := by
            have hp : (‖ζ‖ ^ M) ^ 2 = ‖ζ‖ ^ (2 * M) := by rw [← pow_mul, mul_comm]
            nlinarith [sq_nonneg (1 - ‖ζ‖ ^ M)]
          calc (1 + ‖ζ‖ ^ M) ^ 2 * ‖rhoHat ζ‖ ^ 2
              ≤ 2 * (1 + ‖ζ‖ ^ (2 * M)) * ‖rhoHat ζ‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
            _ = 2 * (‖rhoHat ζ‖ ^ 2 + ‖ζ‖ ^ (2 * M) * ‖rhoHat ζ‖ ^ 2) := by ring)
    have hsc : Integrable (fun ξ : Plane =>
        (1 + ‖η • ξ‖ ^ M) ^ 2 * ‖rhoHat (η • ξ)‖ ^ 2) volume := by
      simpa [dilate] using integrable_comp_dilate 0 hη hrh_int
    have hbw : ∀ ξ : Plane, besselWeight (-(s / 2)) ξ ≤ (1 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ N := by
      intro ξ
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le
        (by nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖)]) hN
    let A : ℝ := (2 * (1 + (2 * Real.pi) ^ 2)) ^ N * (1 + η⁻¹ ^ M)
    have hpt : ∀ ξ : Plane, g₂ ξ ≤ A * (1 + ‖η • ξ‖ ^ M) * ‖rhoHat (η • ξ)‖ := by
      intro ξ
      have hfac : besselWeight (-(s / 2)) ξ * ‖ξ‖ ^ k ≤ A * (1 + ‖η • ξ‖ ^ M) := by
        have h1 : besselWeight (-(s / 2)) ξ ≤
            (1 + (2 * Real.pi) ^ 2) ^ N * (1 + ‖ξ‖ ^ 2) ^ N := by
          refine (hbw ξ).trans ?_
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ N
          nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg ‖ξ‖]
        have h2 : (1 + ‖ξ‖ ^ 2) ^ N * ‖ξ‖ ^ k ≤ 2 ^ N * (1 + ‖ξ‖ ^ M) := by
          by_cases hξ : ‖ξ‖ ≤ 1
          · have ha : (1 + ‖ξ‖ ^ 2) ^ N ≤ 2 ^ N :=
              pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg ξ]) N
            have hb : ‖ξ‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg ξ) hξ
            calc (1 + ‖ξ‖ ^ 2) ^ N * ‖ξ‖ ^ k ≤ 2 ^ N * 1 :=
                  mul_le_mul ha hb (by positivity) (by positivity)
              _ ≤ 2 ^ N * (1 + ‖ξ‖ ^ M) :=
                  mul_le_mul_of_nonneg_left (by linarith [pow_nonneg (norm_nonneg ξ) M])
                    (by positivity)
          · push Not at hξ
            have ha : (1 + ‖ξ‖ ^ 2) ^ N ≤ (2 * ‖ξ‖ ^ 2) ^ N :=
              pow_le_pow_left₀ (by positivity) (by nlinarith) N
            calc (1 + ‖ξ‖ ^ 2) ^ N * ‖ξ‖ ^ k
                ≤ 2 ^ N * ‖ξ‖ ^ (2 * N) * ‖ξ‖ ^ k := by
                  rw [mul_pow, ← pow_mul] at ha
                  exact mul_le_mul_of_nonneg_right ha (by positivity)
              _ = 2 ^ N * ‖ξ‖ ^ M := by rw [mul_assoc, ← pow_add]; simp [M, add_comm]
              _ ≤ 2 ^ N * (1 + ‖ξ‖ ^ M) := by gcongr; linarith
        have h3 : 1 + ‖ξ‖ ^ M ≤ (1 + η⁻¹ ^ M) * (1 + ‖η • ξ‖ ^ M) := by
          have heq : ‖ξ‖ ^ M = η⁻¹ ^ M * ‖η • ξ‖ ^ M := by
            rw [norm_smul, Real.norm_of_nonneg hη.le, mul_pow, ← mul_assoc,
              inv_pow, inv_mul_cancel₀ (by positivity), one_mul]
          rw [heq]
          nlinarith [pow_nonneg (inv_pos.mpr hη).le M, pow_nonneg (norm_nonneg (η • ξ)) M]
        calc besselWeight (-(s / 2)) ξ * ‖ξ‖ ^ k
            ≤ (1 + (2 * Real.pi) ^ 2) ^ N * ((1 + ‖ξ‖ ^ 2) ^ N * ‖ξ‖ ^ k) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ ≤ (1 + (2 * Real.pi) ^ 2) ^ N * (2 ^ N * (1 + ‖ξ‖ ^ M)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (1 + (2 * Real.pi) ^ 2) ^ N * (2 ^ N * ((1 + η⁻¹ ^ M) * (1 + ‖η • ξ‖ ^ M))) := by
              gcongr
          _ = A * (1 + ‖η • ξ‖ ^ M) := by
              dsimp only [A]; rw [mul_pow 2 (1 + (2 * Real.pi) ^ 2) N]; ring
      dsimp [g₂]
      calc besselWeight (-(s / 2)) ξ * ‖rhoHat (η • ξ)‖ * ‖ξ‖ ^ k
          = (besselWeight (-(s / 2)) ξ * ‖ξ‖ ^ k) * ‖rhoHat (η • ξ)‖ := by ring
        _ ≤ (A * (1 + ‖η • ξ‖ ^ M)) * ‖rhoHat (η • ξ)‖ :=
            mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
    have hg₂_meas : AEStronglyMeasurable g₂ volume :=
      (((besselWeight_continuous (-(s / 2))).mul
        (rhoHat.continuous.comp (continuous_id.const_smul η)).norm).mul
        (continuous_norm.pow k)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hg₂_meas).mpr ?_
    refine (hsc.const_mul (A ^ 2)).mono' (hg₂_meas.pow 2)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hnn : 0 ≤ g₂ ξ := mul_nonneg (mul_nonneg (besselWeight_pos _ _).le (norm_nonneg _))
      (pow_nonneg (norm_nonneg _) _)
    calc g₂ ξ ^ 2 ≤ (A * (1 + ‖η • ξ‖ ^ M) * ‖rhoHat (η • ξ)‖) ^ 2 :=
          pow_le_pow_left₀ hnn (hpt ξ) 2
      _ = A ^ 2 * ((1 + ‖η • ξ‖ ^ M) ^ 2 * ‖rhoHat (η • ξ)‖ ^ 2) := by ring
  convert hg₁.integrable_mul hg₂ using 1
  ext ξ
  dsimp [g₁, g₂]
  rw [norm_mul]
  have hcancel : besselWeight (s / 2) ξ * besselWeight (-(s / 2)) ξ = 1 := by
    rw [← besselWeight_add, add_neg_cancel]; simp [besselWeight]
  calc ‖H ξ‖ * ‖rhoHat (η • ξ)‖ * ‖ξ‖ ^ k
      = (besselWeight (s / 2) ξ * besselWeight (-(s / 2)) ξ) *
          (‖H ξ‖ * ‖rhoHat (η • ξ)‖ * ‖ξ‖ ^ k) := by rw [hcancel, one_mul]
    _ = besselWeight (s / 2) ξ * ‖H ξ‖ *
          (besselWeight (-(s / 2)) ξ * ‖rhoHat (η • ξ)‖ * ‖ξ‖ ^ k) := by ring

noncomputable def fourierSynth (K : Plane → ℂ) (x : Plane) : ℂ :=
  ∫ ζ : Plane, K ζ * ↑(Real.fourierChar (inner ℝ x ζ))

lemma hasFDerivAt_fourierChar_plane (ζ x : Plane) :
    HasFDerivAt (fun y : Plane => (↑(Real.fourierChar (inner ℝ y ζ)) : ℂ))
      (((2 * Real.pi * Complex.I : ℂ) * ↑(Real.fourierChar (inner ℝ x ζ))) •
        (Complex.ofRealCLM.comp (innerSL ℝ ζ))) x := by
  have hchar : ∀ y : Plane, (↑(Real.fourierChar (inner ℝ y ζ)) : ℂ) =
      Complex.exp ((2 * Real.pi * Complex.I) * (inner ℝ y ζ : ℂ)) := by
    intro y
    rw [Real.fourierChar_apply]
    congr 1; push_cast; ring
  simp_rw [hchar]
  have hlin : HasFDerivAt (fun y : Plane => (inner ℝ y ζ : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ ζ)) x := by
    have h1 : HasFDerivAt (fun y : Plane => inner ℝ ζ y) (innerSL ℝ ζ) x :=
      (innerSL ℝ ζ).hasFDerivAt
    have h2 : (fun y : Plane => (inner ℝ y ζ : ℂ)) = fun y => (inner ℝ ζ y : ℂ) := by
      ext y; rw [real_inner_comm]
    rw [h2]; exact Complex.ofRealCLM.hasFDerivAt.comp x h1
  have hmul : HasFDerivAt (fun y : Plane => (2 * Real.pi * Complex.I) * (inner ℝ y ζ : ℂ))
      ((2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ))) x :=
    hlin.const_mul (2 * Real.pi * Complex.I)
  have hexp := (Complex.hasDerivAt_exp ((2 * Real.pi * Complex.I) * (inner ℝ x ζ : ℂ))).comp_hasFDerivAt
    x hmul
  refine hexp.congr_fderiv ?_
  ext v
  simp only [smul_apply, Complex.ofRealCLM_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, ← hchar x]
  ring

lemma hasFDerivAt_fourierSynth_raw {K : Plane → ℂ} (hmeas : AEStronglyMeasurable K volume)
    (hint0 : Integrable (fun ζ : Plane => ‖K ζ‖) volume)
    (hint1 : Integrable (fun ζ : Plane => ‖K ζ‖ * ‖ζ‖) volume) (x : Plane) :
    HasFDerivAt (fourierSynth K)
      (∫ ζ : Plane, (K ζ * ((2 * Real.pi * Complex.I) * ↑(Real.fourierChar (inner ℝ x ζ)))) •
        (Complex.ofRealCLM.comp (innerSL ℝ ζ))) x ∧
    Integrable (fun ζ : Plane =>
      (K ζ * ((2 * Real.pi * Complex.I) * ↑(Real.fourierChar (inner ℝ x ζ)))) •
        (Complex.ofRealCLM.comp (innerSL ℝ ζ))) volume := by
  let F : Plane → Plane → ℂ := fun y ζ => K ζ * ↑(Real.fourierChar (inner ℝ y ζ))
  let F' : Plane → Plane → (Plane →L[ℝ] ℂ) := fun y ζ =>
    (K ζ * ((2 * Real.pi * Complex.I) * ↑(Real.fourierChar (inner ℝ y ζ)))) •
      (Complex.ofRealCLM.comp (innerSL ℝ ζ))
  let bound : Plane → ℝ := fun ζ => (2 * Real.pi) * (‖K ζ‖ * ‖ζ‖)
  have hFmeas : ∀ y, AEStronglyMeasurable (F y) volume := fun y =>
    hmeas.mul (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_const.inner continuous_id))).aestronglyMeasurable
  have hFint : Integrable (F x) volume :=
    hint0.mono' (hFmeas x) (Filter.Eventually.of_forall fun ζ => by
      change ‖K ζ * ↑(Real.fourierChar (inner ℝ x ζ))‖ ≤ ‖K ζ‖
      rw [norm_mul, norm_fourierChar_coe, mul_one])
  have hclm_cont : Continuous (fun ζ : Plane => Complex.ofRealCLM.comp (innerSL ℝ ζ)) := by
    have : (fun ζ : Plane => Complex.ofRealCLM.comp (innerSL ℝ ζ)) =
        fun ζ => ∑ i : Fin 2, ζ i • (Complex.ofRealCLM.comp (EuclideanSpace.proj i)) := by
      ext ζ v
      simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
    rw [this]
    exact continuous_finsetSum _ fun i _ =>
      ((EuclideanSpace.proj i).continuous).smul continuous_const
  have hF'meas : AEStronglyMeasurable (F' x) volume :=
    (hmeas.mul ((continuous_const.mul (continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp
        (continuous_const.inner continuous_id)))).aestronglyMeasurable)).smul
      hclm_cont.aestronglyMeasurable
  have hbd : ∀ ζ : Plane, ∀ y ∈ (Set.univ : Set Plane), ‖F' y ζ‖ ≤ bound ζ := by
    intro ζ y _
    have hnorm_clm : ‖Complex.ofRealCLM.comp (innerSL ℝ ζ)‖ ≤ ‖ζ‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg ζ) fun v => ?_
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        Complex.norm_real, innerSL_apply_apply]
      exact (real_inner_comm ζ v ▸ abs_real_inner_le_norm v ζ).trans (mul_comm _ _).le
    have hpi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    calc ‖F' y ζ‖
        = ‖K ζ‖ * (2 * Real.pi) * ‖Complex.ofRealCLM.comp (innerSL ℝ ζ)‖ := by
          simp only [F', norm_smul, norm_mul, hpi, norm_fourierChar_coe, mul_one]
      _ ≤ ‖K ζ‖ * (2 * Real.pi) * ‖ζ‖ :=
          mul_le_mul_of_nonneg_left hnorm_clm (mul_nonneg (norm_nonneg _) (by positivity))
      _ = bound ζ := by dsimp [bound]; ring
  have hderiv : HasFDerivAt (fourierSynth K) (∫ ζ : Plane, F' x ζ) x :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (Filter.Eventually.of_forall hFmeas) hFint hF'meas
      (Filter.Eventually.of_forall hbd) (hint1.const_mul (2 * Real.pi))
      (Filter.Eventually.of_forall fun ζ y _ => by
        have h0 := (hasFDerivAt_fourierChar_plane ζ y).const_mul (K ζ)
        refine h0.congr_fderiv ?_
        ext v; simp only [F', smul_apply, ContinuousLinearMap.comp_apply,
          Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]; ring)
  exact ⟨hderiv, (hint1.const_mul (2 * Real.pi)).mono' hF'meas
    (Filter.Eventually.of_forall fun ζ => hbd ζ x trivial)⟩

lemma hasFDerivAt_fourierSynth {K : Plane → ℂ} (hmeas : AEStronglyMeasurable K volume)
    (hint0 : Integrable (fun ζ : Plane => ‖K ζ‖) volume)
    (hint1 : Integrable (fun ζ : Plane => ‖K ζ‖ * ‖ζ‖) volume) (x : Plane) :
    HasFDerivAt (fourierSynth K)
      (∑ i : Fin 2, fourierSynth (fun ζ => K ζ * (2 * Real.pi * Complex.I * (ζ i : ℂ))) x •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj i))) x := by
  let F' : Plane → (Plane →L[ℝ] ℂ) := fun ζ =>
    (K ζ * ((2 * Real.pi * Complex.I) * ↑(Real.fourierChar (inner ℝ x ζ)))) •
      (Complex.ofRealCLM.comp (innerSL ℝ ζ))
  rcases hasFDerivAt_fourierSynth_raw hmeas hint0 hint1 x with ⟨hderiv, hF'int⟩
  refine hderiv.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  rw [ContinuousLinearMap.integral_apply hF'int]
  have hr_app : ((∑ i : Fin 2,
      fourierSynth (fun ζ => K ζ * (2 * ↑Real.pi * Complex.I * ↑(ζ i))) x •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj i))) v) =
      ∑ i : Fin 2, fourierSynth (fun ζ => K ζ * (2 * ↑Real.pi * Complex.I * ↑(ζ i))) x * ↑(v i) := by
    simp only [Fin.sum_univ_two, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]; rfl
  have hl_app : (∫ ζ : Plane, F' ζ v) =
      ∫ ζ : Plane, K ζ * (2 * ↑Real.pi * Complex.I * ↑(Real.fourierChar (inner ℝ x ζ))) *
        ↑(inner ℝ ζ v) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [F', smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
  rw [hr_app, hl_app]
  have hint_coord : ∀ i : Fin 2, Integrable (fun ζ : Plane =>
      (K ζ * (2 * Real.pi * Complex.I * (ζ i : ℂ)) * ↑(Real.fourierChar (inner ℝ x ζ))) *
        (v i : ℂ)) volume := by
    intro i
    refine ((hint1.const_mul (2 * Real.pi)).mul_const ‖v i‖).mono'
      (((hmeas.mul (continuous_const.mul (Complex.continuous_ofReal.comp
        (EuclideanSpace.proj i).continuous)).aestronglyMeasurable).mul
        (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_const.inner continuous_id))).aestronglyMeasurable).mul
        aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun ζ => by
        simp only [norm_mul, norm_fourierChar_coe, mul_one, Complex.norm_I, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        have hci : ‖ζ i‖ ≤ ‖ζ‖ := PiLp.norm_apply_le ζ i
        calc ‖K ζ‖ * (2 * Real.pi * ‖ζ i‖) * ‖v i‖
            ≤ ‖K ζ‖ * (2 * Real.pi * ‖ζ‖) * ‖v i‖ := by gcongr
          _ = 2 * Real.pi * (‖K ζ‖ * ‖ζ‖) * ‖v i‖ := by ring)
  simp_rw [fourierSynth, ← integral_mul_const]
  rw [Fin.sum_univ_two, ← integral_add (hint_coord 0) (hint_coord 1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  have hin : (inner ℝ ζ v : ℂ) = (ζ 0 : ℂ) * (v 0 : ℂ) + (ζ 1 : ℂ) * (v 1 : ℂ) := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  dsimp only
  rw [hin]
  ring

lemma rapid_decay_step (i : Fin 2) {K : Plane → ℂ} (hmeas : AEStronglyMeasurable K volume)
    (hint : ∀ k : ℕ, Integrable (fun ζ : Plane => ‖K ζ‖ * ‖ζ‖ ^ k) volume) :
    AEStronglyMeasurable (fun ζ => K ζ * (2 * ↑Real.pi * Complex.I * ↑(ζ i))) volume ∧
      ∀ k : ℕ, Integrable (fun ζ : Plane =>
        ‖K ζ * (2 * ↑Real.pi * Complex.I * ↑(ζ i))‖ * ‖ζ‖ ^ k) volume := by
  have hm : AEStronglyMeasurable (fun ζ => K ζ * (2 * ↑Real.pi * Complex.I * ↑(ζ i))) volume :=
    hmeas.mul (continuous_const.mul (Complex.continuous_ofReal.comp
      (EuclideanSpace.proj i).continuous)).aestronglyMeasurable
  refine ⟨hm, fun k => ?_⟩
  refine ((hint (k + 1)).const_mul (2 * Real.pi)).mono'
    (hm.norm.mul (continuous_norm.pow k).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ζ => ?_)
  change |‖K ζ * (2 * ↑Real.pi * Complex.I * ↑(ζ i))‖ * ‖ζ‖ ^ k| ≤ _
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
  have hpi : ‖(2 * ↑Real.pi * Complex.I * (ζ i : ℂ) : ℂ)‖ = 2 * Real.pi * ‖ζ i‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real]
  rw [norm_mul, hpi]
  have hci : ‖ζ i‖ ≤ ‖ζ‖ := PiLp.norm_apply_le ζ i
  calc ‖K ζ‖ * (2 * Real.pi * ‖ζ i‖) * ‖ζ‖ ^ k
      ≤ ‖K ζ‖ * (2 * Real.pi * ‖ζ‖) * ‖ζ‖ ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hci (mul_nonneg zero_le_two Real.pi_pos.le))
            (norm_nonneg _))
          (pow_nonneg (norm_nonneg _) _)
    _ = 2 * Real.pi * (‖K ζ‖ * ‖ζ‖ ^ (k + 1)) := by rw [pow_succ]; ring

lemma contDiff_nat_fourierSynth : ∀ (n : ℕ) {K : Plane → ℂ},
    AEStronglyMeasurable K volume →
    (∀ k : ℕ, Integrable (fun ζ : Plane => ‖K ζ‖ * ‖ζ‖ ^ k) volume) →
    ContDiff ℝ n (fourierSynth K)
  | 0, K, hmeas, hint => by
      rw [Nat.cast_zero, contDiff_zero]
      have hd : Differentiable ℝ (fourierSynth K) := fun x =>
        (hasFDerivAt_fourierSynth hmeas (by simpa only [pow_zero, mul_one] using hint 0)
          (by simpa only [pow_one] using hint 1) x).differentiableAt
      exact hd.continuous
  | n + 1, K, hmeas, hint => by
      have hdf : ∀ x, HasFDerivAt (fourierSynth K)
          (∑ i : Fin 2, fourierSynth (fun ζ => K ζ * (2 * Real.pi * Complex.I * (ζ i : ℂ))) x •
            (Complex.ofRealCLM.comp (EuclideanSpace.proj i))) x :=
        fun x => hasFDerivAt_fourierSynth hmeas
          (by simpa only [pow_zero, mul_one] using hint 0)
          (by simpa only [pow_one] using hint 1) x
      have hfeq : fderiv ℝ (fourierSynth K) = fun x =>
          ∑ i : Fin 2, fourierSynth (fun ζ => K ζ * (2 * Real.pi * Complex.I * (ζ i : ℂ))) x •
            (Complex.ofRealCLM.comp (EuclideanSpace.proj i)) :=
        funext fun x => (hdf x).fderiv
      have hsum : ContDiff ℝ n (fderiv ℝ (fourierSynth K)) := by
        rw [hfeq]
        refine ContDiff.sum fun i _ => ?_
        rcases rapid_decay_step i hmeas hint with ⟨hmi, hii⟩
        have hih : ContDiff ℝ n
            (fourierSynth (fun ζ => K ζ * (2 * ↑Real.pi * Complex.I * ↑(ζ i)))) :=
          contDiff_nat_fourierSynth n hmi hii
        exact hih.smul contDiff_const
      exact contDiff_succ_iff_fderiv.mpr
        ⟨fun x => (hdf x).differentiableAt, by simp, hsum⟩

lemma contDiff_fourierSynth {K : Plane → ℂ} (hmeas : AEStronglyMeasurable K volume)
    (hint : ∀ k : ℕ, Integrable (fun ζ : Plane => ‖K ζ‖ * ‖ζ‖ ^ k) volume) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fourierSynth K) :=
  contDiff_infty.mpr fun n => contDiff_nat_fourierSynth n hmeas hint

noncomputable def scaledTestFn (x₀ : Plane) (lam η : ℝ) (x y : Plane) : ℝ :=
  lam⁻¹ ^ 2 * rhoScaled η (x - dilate x₀ lam⁻¹ y)

noncomputable def scaledKernelFn (x₀ : Plane) (lam η : ℝ) (x y : Plane) : ℝ :=
  lam⁻¹ ^ 3 * rhoScaled η (x - dilate x₀ lam⁻¹ y)

lemma scaledTestFn_smooth (x₀ : Plane) (lam η : ℝ) (x : Plane) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scaledTestFn x₀ lam η x) :=
  contDiff_const.mul (rhoScaled_contDiff.comp (contDiff_const.sub (contDiff_dilate x₀ lam⁻¹)))

lemma scaledKernelFn_smooth (x₀ : Plane) (lam η : ℝ) (x : Plane) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (scaledKernelFn x₀ lam η x) :=
  contDiff_const.mul (rhoScaled_contDiff.comp (contDiff_const.sub (contDiff_dilate x₀ lam⁻¹)))

lemma scaledTestFn_tsupport_subset (x₀ : Plane) {lam η : ℝ} (_hlam : 0 < lam) (hη : 0 < η)
    (x : Plane) :
    tsupport (scaledTestFn x₀ lam η x) ⊆ {y : Plane | ‖dilate x₀ lam⁻¹ y - x‖ ≤ η} := by
  refine closure_minimal (fun y hy => ?_)
    (isClosed_le ((contDiff_dilate x₀ lam⁻¹ (n := 0)).continuous.sub continuous_const).norm
      continuous_const)
  change ‖dilate x₀ lam⁻¹ y - x‖ ≤ η
  by_contra hgt; push Not at hgt
  rw [norm_sub_rev] at hgt
  exact hy (by simp [scaledTestFn, rhoScaled_eq_zero hη hgt.le])

lemma scaledTestFn_hasCompactSupport (x₀ : Plane) {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η)
    (x : Plane) : HasCompactSupport (scaledTestFn x₀ lam η x) := by
  have hsub := scaledTestFn_tsupport_subset x₀ hlam hη x
  have hball : {y : Plane | ‖dilate x₀ lam⁻¹ y - x‖ ≤ η} ⊆
      Metric.closedBall (dilate x₀ lam x) (lam * η) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have : y - dilate x₀ lam x = lam • (dilate x₀ lam⁻¹ y - x) := by
      simp [dilate, smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hlam.ne']; module
    rw [this, norm_smul, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left hy hlam.le
  exact (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hsub.trans hball)

lemma scaledKernelFn_hasCompactSupport (x₀ : Plane) {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η)
    (x : Plane) : HasCompactSupport (scaledKernelFn x₀ lam η x) := by
  have : scaledKernelFn x₀ lam η x = fun y => lam⁻¹ * scaledTestFn x₀ lam η x y := by
    ext y; simp [scaledKernelFn, scaledTestFn]; ring
  rw [this]; exact (scaledTestFn_hasCompactSupport x₀ hlam hη x).mul_left

noncomputable def regField (U : SchwartzMap Plane ℝ →L[ℝ] ℝ) (x₀ : Plane) {lam η : ℝ}
    (hlam : 0 < lam) (hη : 0 < η) (x : Plane) : ℝ :=
  U ((scaledKernelFn_hasCompactSupport x₀ hlam hη x).toSchwartzMap
    (scaledKernelFn_smooth x₀ lam η x))

lemma fourierInv_scaledKernelFn (x₀ : Plane) {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η)
    (x ξ : Plane) :
    FourierTransform.fourierInv (fun y : Plane => (scaledKernelFn x₀ lam η x y : ℂ)) ξ =
      ((lam⁻¹ : ℝ) : ℂ) * ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ ξ)) *
        rhoHat (η • (lam • ξ)) * ↑(Real.fourierChar (inner ℝ x (lam • ξ))) := by
  rw [Real.fourierInv_eq]
  have h1 := integral_comp_dilate x₀ hlam
    (fun y : Plane => Real.fourierChar (inner ℝ y ξ) • (scaledKernelFn x₀ lam η x y : ℂ))
  have h1' : (∫ y : Plane, Real.fourierChar (inner ℝ y ξ) • (scaledKernelFn x₀ lam η x y : ℂ)) =
      ((lam ^ 2 : ℝ) : ℂ) * ∫ u : Plane, Real.fourierChar (inner ℝ (dilate x₀ lam u) ξ) •
        (scaledKernelFn x₀ lam η x (dilate x₀ lam u) : ℂ) := by
    rw [← Complex.real_smul]
    have hmul := congr_arg (fun v : ℂ => (lam ^ 2 : ℝ) • v) h1
    simp only [smul_smul, ← mul_pow, mul_inv_cancel₀ hlam.ne', one_pow, one_smul] at hmul
    exact hmul.symm
  rw [h1']
  have h2 : (∫ u : Plane, Real.fourierChar (inner ℝ (dilate x₀ lam u) ξ) •
      ((lam : ℂ)⁻¹ ^ 3 * (rhoScaled η (x - u) : ℂ))) =
      ∫ w : Plane, Real.fourierChar (inner ℝ (dilate x₀ lam (x - w)) ξ) •
        ((lam : ℂ)⁻¹ ^ 3 * (rhoScaled η w : ℂ)) :=
    by simpa only [sub_sub_cancel] using (integral_sub_left_eq_self
      (fun u => Real.fourierChar (inner ℝ (dilate x₀ lam u) ξ) •
        ((lam : ℂ)⁻¹ ^ 3 * (rhoScaled η (x - u) : ℂ))) volume x).symm
  simp only [scaledKernelFn, inv_dilate x₀ hlam.ne', Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_inv]
  rw [h2]
  have h3' : (∫ w : Plane, Real.fourierChar (inner ℝ (dilate x₀ lam (x - w)) ξ) •
      (((lam⁻¹ : ℂ) ^ 3) * (rhoScaled η w : ℂ))) =
      ((η ^ 2 : ℝ) : ℂ) * ∫ z : Plane,
        Real.fourierChar (inner ℝ (dilate x₀ lam (x - η • z)) ξ) •
          (((lam⁻¹ : ℂ) ^ 3) * (((η⁻¹ ^ 2 : ℝ) : ℂ) * (rho z : ℂ))) := by
    have h3 := integral_comp_dilate 0 hη (fun w : Plane =>
      Real.fourierChar (inner ℝ (dilate x₀ lam (x - w)) ξ) •
        (((lam⁻¹ : ℂ) ^ 3) * (rhoScaled η w : ℂ)))
    have hd0 : ∀ z : Plane, dilate 0 η z = η • z := fun z => by simp [dilate]
    have hmul := congr_arg (fun v : ℂ => (η ^ 2 : ℝ) • v) h3
    simp only [hd0, smul_smul, ← mul_pow, mul_inv_cancel₀ hη.ne', one_pow, one_smul] at hmul
    rw [← hmul, Complex.real_smul]
    congr 2; ext z
    have hsc : η⁻¹ • (η • z) = z := by rw [smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
    dsimp only [rhoScaled]; rw [hsc, Complex.ofReal_mul]
  rw [h3', rhoHat_apply]
  have hphase : ∀ z : Plane, (↑(Real.fourierChar (inner ℝ (dilate x₀ lam (x - η • z)) ξ)) : ℂ) =
      ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ ξ)) *
        ↑(Real.fourierChar (inner ℝ x (lam • ξ))) *
        ↑(Real.fourierChar (-inner ℝ z (η • (lam • ξ)))) := by
    intro z
    have harg : inner ℝ (dilate x₀ lam (x - η • z)) ξ =
        ((1 - lam) * inner ℝ x₀ ξ + inner ℝ x (lam • ξ)) + (-inner ℝ z (η • (lam • ξ))) := by
      simp only [dilate, inner_add_left, inner_smul_left, inner_sub_left,
        inner_smul_right, starRingEnd_apply, star_trivial]
      ring
    rw [harg, Real.fourierChar.map_add_eq_mul, Real.fourierChar.map_add_eq_mul,
      Circle.coe_mul, Circle.coe_mul]
  have hpull : (fun z : Plane =>
      Real.fourierChar (inner ℝ (dilate x₀ lam (x - η • z)) ξ) •
        ((lam⁻¹ : ℂ) ^ 3 * (((η⁻¹ ^ 2 : ℝ) : ℂ) * (rho z : ℂ)))) =
      fun z : Plane =>
        ((lam⁻¹ : ℂ) ^ 3 * ((η⁻¹ ^ 2 : ℝ) : ℂ) *
          ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ ξ)) *
          ↑(Real.fourierChar (inner ℝ x (lam • ξ)))) *
          (Real.fourierChar (-inner ℝ z (η • (lam • ξ))) • (rho z : ℂ)) := by
    ext z; rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul, hphase z]; ring
  rw [hpull, integral_const_mul]
  have hl : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have he : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  push_cast
  field_simp [hl, he]

lemma regField_eq_fourierSynth {s : ℝ} {U : SchwartzMap Plane ℝ →L[ℝ] ℝ} {Uhat : Plane → ℂ}
    (hU : HasSobolevFourier s U Uhat) (x₀ : Plane) {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η)
    (x : Plane) :
    (regField U x₀ hlam hη x : ℂ) =
      fourierSynth (fun ζ => dilateHat x₀ lam Uhat ζ * rhoHat (η • ζ)) x := by
  simp only [regField, hU.2.2]
  have hcoe : (fun y : Plane =>
      (((scaledKernelFn_hasCompactSupport x₀ hlam hη x).toSchwartzMap
        (scaledKernelFn_smooth x₀ lam η x) y : ℝ) : ℂ)) =
      fun y => (scaledKernelFn x₀ lam η x y : ℂ) := rfl
  rw [hcoe]
  simp_rw [fourierInv_scaledKernelFn x₀ hlam hη x]
  rw [fourierSynth]
  have hch := integral_comp_dilate 0 (inv_pos.mpr hlam)
    (fun ξ : Plane => Uhat ξ *
      (((lam⁻¹ : ℝ) : ℂ) * ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ ξ)) *
        rhoHat (η • (lam • ξ)) * ↑(Real.fourierChar (inner ℝ x (lam • ξ)))))
  simp only [dilate, sub_zero, zero_add, inv_inv, Complex.real_smul, Complex.ofReal_pow] at hch
  have hl : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hch' : (∫ ξ : Plane, Uhat ξ *
      (((lam⁻¹ : ℝ) : ℂ) * ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ ξ)) *
        rhoHat (η • (lam • ξ)) * ↑(Real.fourierChar (inner ℝ x (lam • ξ))))) =
      ((lam : ℂ)⁻¹ ^ 2) * ∫ ζ : Plane, Uhat (lam⁻¹ • ζ) *
        (((lam⁻¹ : ℝ) : ℂ) * ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ (lam⁻¹ • ζ))) *
          rhoHat (η • (lam • (lam⁻¹ • ζ))) *
          ↑(Real.fourierChar (inner ℝ x (lam • (lam⁻¹ • ζ))))) := by
    have hmul := congr_arg (fun z : ℂ => ((lam : ℂ)⁻¹ ^ 2) * z) hch
    have hci : (lam : ℂ)⁻¹ ^ 2 * (lam : ℂ) ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hl, one_pow]
    rw [← mul_assoc, hci, one_mul] at hmul
    exact hmul.symm
  rw [hch', ← integral_const_mul]
  congr 1; ext ζ
  simp only [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, dilateHat]
  push_cast; ring

lemma regField_contDiff {s : ℝ} (hs : s ≤ 0) {U : SchwartzMap Plane ℝ →L[ℝ] ℝ} {Uhat : Plane → ℂ}
    (hU : HasSobolevFourier s U Uhat) (x₀ : Plane) {lam η : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hη : 0 < η) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (regField U x₀ h0 hη) := by
  let K : Plane → ℂ := fun ζ => dilateHat x₀ lam Uhat ζ * rhoHat (η • ζ)
  rcases dilateHat_integrable x₀ h0 h1 hU.1 hU.2.1 hs with ⟨hd_meas, hd_int⟩
  have hK_meas : AEStronglyMeasurable K volume :=
    hd_meas.mul (rhoHat.continuous.comp (continuous_id.const_smul η)).aestronglyMeasurable
  have hK_int : ∀ k : ℕ, Integrable (fun ζ => ‖K ζ‖ * ‖ζ‖ ^ k) volume :=
    fun k => rapid_decay_mul_rhoHat hd_meas hd_int hη k
  have heq : regField U x₀ h0 hη = fun x => (fourierSynth K x).re := by
    ext x
    have := congr_arg Complex.re (regField_eq_fourierSynth hU x₀ h0 hη x)
    simpa using this
  rw [heq]
  exact Complex.reCLM.contDiff.comp (contDiff_fourierSynth hK_meas hK_int)

lemma regField_hasSobolevFourier {s : ℝ} (hs : s ≤ 0) {U : SchwartzMap Plane ℝ →L[ℝ] ℝ}
    {Uhat : Plane → ℂ} (hU : HasSobolevFourier s U Uhat) (x₀ : Plane) {lam η : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) (hη : 0 < η) :
    ∃ T : SchwartzMap Plane ℝ →L[ℝ] ℝ,
      HasSobolevFourier s T (fun ζ => dilateHat x₀ lam Uhat ζ * rhoHat (η • ζ)) ∧
      ∀ Ω : Set Plane, restrictToDomain Ω T = toDistribution Ω (regField U x₀ h0 hη) := by
  let V := regField U x₀ h0 hη
  let K : Plane → ℂ := fun ζ => dilateHat x₀ lam Uhat ζ * rhoHat (η • ζ)
  rcases dilateHat_integrable x₀ h0 h1 hU.1 hU.2.1 hs with ⟨hd_meas, hd_int⟩
  have hK_meas : AEStronglyMeasurable K volume :=
    hd_meas.mul (rhoHat.continuous.comp (continuous_id.const_smul η)).aestronglyMeasurable
  have hK0 : Integrable (fun ζ => ‖K ζ‖) volume := by
    simpa only [K, pow_zero, mul_one] using rapid_decay_mul_rhoHat hd_meas hd_int hη 0
  let M : ℝ := ∫ ζ, ‖K ζ‖
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hbd : ∀ x : Plane, |V x| ≤ M := by
    intro x
    have : |V x| = ‖(V x : ℂ)‖ := by simp [Real.norm_eq_abs]
    rw [this, regField_eq_fourierSynth hU x₀ h0 hη x, fourierSynth]
    calc ‖∫ ζ, K ζ * ↑(Real.fourierChar (inner ℝ x ζ))‖
        ≤ ∫ ζ, ‖K ζ * ↑(Real.fourierChar (inner ℝ x ζ))‖ := norm_integral_le_integral_norm _
      _ = M := by simp [M]
  have hVcont : Continuous V := (regField_contDiff hs hU x₀ h0 h1 hη).continuous
  let T := boundedToTempDist V hVcont.aestronglyMeasurable M hM0 hbd
  refine ⟨T, ⟨hK_meas, ?_, ?_⟩, ?_⟩
  · refine hd_int.mono' ((besselWeight_continuous s).aestronglyMeasurable.mul (hK_meas.norm.pow 2))
      (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (besselWeight_pos s ζ).le (sq_nonneg _))]
    simp only [norm_mul, mul_pow, ← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg (besselWeight_pos s ζ).le (sq_nonneg _))
      (by nlinarith [rhoHat_norm_le_one (η • ζ), norm_nonneg (rhoHat (η • ζ))])
  · intro ψ
    rw [boundedToTempDist_apply,
      show (((∫ x : Plane, V x * ψ x : ℝ) : ℂ)) = ∫ x : Plane, ((V x * ψ x : ℝ) : ℂ)
        from integral_ofReal.symm]
    have hlhs : (∫ x : Plane, ((V x * ψ x : ℝ) : ℂ)) =
        ∫ x : Plane, ∫ ζ : Plane, (K ζ * ↑(Real.fourierChar (inner ℝ x ζ))) * (ψ x : ℂ) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change ((V x * ψ x : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, regField_eq_fourierSynth hU x₀ h0 hη x, fourierSynth,
        ← integral_mul_const]
    have hprod : Integrable (fun p : Plane × Plane =>
        (K p.2 * ↑(Real.fourierChar (inner ℝ p.1 p.2))) * (ψ p.1 : ℂ))
        (volume.prod volume) := by
      refine (ψ.integrable.norm.mul_prod hK0).mono'
        (((hK_meas.comp_snd).mul (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
          (continuous_fst.inner continuous_snd))).aestronglyMeasurable).mul
          (Complex.continuous_ofReal.comp ψ.continuous).aestronglyMeasurable.comp_fst)
        (Filter.Eventually.of_forall fun p => by simp [mul_comm])
    have hswap : (∫ x : Plane, ∫ ζ : Plane, K ζ * ↑(Real.fourierChar (inner ℝ x ζ)) * (ψ x : ℂ)) =
        ∫ ζ : Plane, ∫ x : Plane, K ζ * ↑(Real.fourierChar (inner ℝ x ζ)) * (ψ x : ℂ) :=
      integral_integral_swap hprod
    have hrhs_eq : (∫ ζ : Plane, ∫ x : Plane,
        K ζ * ↑(Real.fourierChar (inner ℝ x ζ)) * (ψ x : ℂ)) =
        ∫ ζ : Plane, K ζ * FourierTransform.fourierInv (fun x : Plane => (ψ x : ℂ)) ζ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      change (∫ x : Plane, K ζ * ↑(Real.fourierChar (inner ℝ x ζ)) * (ψ x : ℂ)) =
        K ζ * FourierTransform.fourierInv (fun x : Plane => (ψ x : ℂ)) ζ
      rw [Real.fourierInv_eq, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Circle.smul_def, smul_eq_mul, mul_assoc]
    exact hlhs.trans (hswap.trans hrhs_eq)
  · intro Ω; ext φ
    simp only [restrictToDomain, toDistribution, T, boundedToTempDist_apply]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have : φ.1 x = 0 :=
      Function.notMem_support.mp fun hs => hx (φ.2.2.2 (subset_tsupport _ hs))
    simp [this]

lemma partialDeriv_scaledTestFn (i : Fin 2) (x₀ : Plane) {lam η : ℝ}
    (x y : Plane) :
    partialDeriv i (scaledTestFn x₀ lam η x) y =
      -(lam⁻¹ ^ 3 * partialDeriv i (rhoScaled η) (x - dilate x₀ lam⁻¹ y)) := by
  have hd1 : HasFDerivAt (dilate x₀ lam⁻¹) (lam⁻¹ • ContinuousLinearMap.id ℝ Plane) y := by
    have h0 : HasFDerivAt (fun z : Plane => lam⁻¹ • (z - x₀))
        (lam⁻¹ • ContinuousLinearMap.id ℝ Plane) y :=
      ((hasFDerivAt_id y).sub_const x₀).const_smul lam⁻¹
    exact h0.const_add x₀
  have hd2 : HasFDerivAt (fun z => x - dilate x₀ lam⁻¹ z)
      (-(lam⁻¹ • ContinuousLinearMap.id ℝ Plane)) y :=
    hd1.const_sub x
  have hd3 : HasFDerivAt (scaledTestFn x₀ lam η x)
      ((lam⁻¹ ^ 2) • ((fderiv ℝ (rhoScaled η) (x - dilate x₀ lam⁻¹ y)).comp
        (-(lam⁻¹ • ContinuousLinearMap.id ℝ Plane)))) y :=
    ((rhoScaled_contDiff.differentiable (by simp) _).hasFDerivAt.comp y hd2).const_smul (lam⁻¹ ^ 2)
  simp only [partialDeriv, hd3.fderiv, smul_apply,
    ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, map_smul, smul_eq_mul]
  ring

lemma fourierInv_partialDeriv (i : Fin 2) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hsupp : HasCompactSupport φ) (ξ : Plane) :
    FourierTransform.fourierInv (fun y : Plane => (partialDeriv i φ y : ℂ)) ξ =
      -(2 * Real.pi * Complex.I * (ξ i : ℂ)) *
        FourierTransform.fourierInv (fun y : Plane => (φ y : ℂ)) ξ := by
  let c : Plane → ℝ := fun y => Real.cos (2 * Real.pi * inner ℝ y ξ)
  let sn : Plane → ℝ := fun y => Real.sin (2 * Real.pi * inner ℝ y ξ)
  have hc_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))
  have hs_diff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) sn :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))
  have hchar : ∀ y : Plane, (↑(Real.fourierChar (inner ℝ y ξ)) : ℂ) =
      (c y : ℂ) + Complex.I * (sn y : ℂ) := by
    intro y
    rw [Real.fourierChar_apply, Complex.exp_mul_I]
    simp [c, sn, mul_comm Complex.I]
  have hpdc : ∀ y, partialDeriv i c y = -(2 * Real.pi * ξ i) * sn y := by
    intro y
    have h1 : HasFDerivAt (fun z => 2 * Real.pi * inner ℝ z ξ)
        ((2 * Real.pi) • innerSL ℝ ξ) y :=
      by
        have heq : (fun z : Plane => 2 * Real.pi * inner ℝ z ξ) =
            fun z => 2 * Real.pi * inner ℝ ξ z := by ext z; rw [real_inner_comm]
        rw [heq]; exact (innerSL ℝ ξ).hasFDerivAt.const_mul (2 * Real.pi)
    have h2 := (Real.hasDerivAt_cos (2 * Real.pi * inner ℝ y ξ)).comp_hasFDerivAt y h1
    change (fderiv ℝ (Real.cos ∘ fun z => 2 * Real.pi * inner ℝ z ξ) y) (EuclideanSpace.single i 1) = _
    rw [h2.fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, sn]
    have : inner ℝ ξ (EuclideanSpace.single i 1) = ξ i := by
      simp [PiLp.inner_apply, PiLp.single_apply]
    rw [this]; ring
  have hpds : ∀ y, partialDeriv i sn y = (2 * Real.pi * ξ i) * c y := by
    intro y
    have h1 : HasFDerivAt (fun z => 2 * Real.pi * inner ℝ z ξ)
        ((2 * Real.pi) • innerSL ℝ ξ) y :=
      by
        have heq : (fun z : Plane => 2 * Real.pi * inner ℝ z ξ) =
            fun z => 2 * Real.pi * inner ℝ ξ z := by ext z; rw [real_inner_comm]
        rw [heq]; exact (innerSL ℝ ξ).hasFDerivAt.const_mul (2 * Real.pi)
    have h2 := (Real.hasDerivAt_sin (2 * Real.pi * inner ℝ y ξ)).comp_hasFDerivAt y h1
    change (fderiv ℝ (Real.sin ∘ fun z => 2 * Real.pi * inner ℝ z ξ) y) (EuclideanSpace.single i 1) = _
    rw [h2.fderiv]; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, c]
    have : inner ℝ ξ (EuclideanSpace.single i 1) = ξ i := by
      simp [PiLp.inner_apply, PiLp.single_apply]
    rw [this]; ring
  have hsupp_pd : HasCompactSupport (partialDeriv i φ) :=
    hsupp.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset i φ)
  have hpd_cont : Continuous (partialDeriv i φ) := (contDiff_partialDeriv i hφ).continuous
  have hsplit : ∀ g : Plane → ℝ, Continuous g → HasCompactSupport g →
      FourierTransform.fourierInv (fun y : Plane => (g y : ℂ)) ξ =
        ((∫ y, c y * g y : ℝ) : ℂ) + Complex.I * ((∫ y, sn y * g y : ℝ) : ℂ) := by
    intro g hg hgs
    rw [Real.fourierInv_eq]
    have hexp : (fun y : Plane => Real.fourierChar (inner ℝ y ξ) • (g y : ℂ)) =
        fun y => (c y : ℂ) * (g y : ℂ) + Complex.I * ((sn y : ℂ) * (g y : ℂ)) := by
      ext y; rw [Circle.smul_def, hchar y]; ring
    rw [hexp]
    have hi1 : Integrable (fun y => (c y : ℂ) * (g y : ℂ)) :=
      ((Complex.continuous_ofReal.comp hc_diff.continuous).mul
        (Complex.continuous_ofReal.comp hg)).integrable_of_hasCompactSupport
        (hgs.comp_left Complex.ofReal_zero).mul_left
    have hi2 : Integrable (fun y => Complex.I * ((sn y : ℂ) * (g y : ℂ))) :=
      (((Complex.continuous_ofReal.comp hs_diff.continuous).mul
        (Complex.continuous_ofReal.comp hg)).integrable_of_hasCompactSupport
        (hgs.comp_left Complex.ofReal_zero).mul_left).const_mul Complex.I
    rw [integral_add hi1 hi2, integral_const_mul]
    simp_rw [← Complex.ofReal_mul]
    rw [show (∫ y : Plane, ((c y * g y : ℝ) : ℂ)) = ((∫ y : Plane, c y * g y : ℝ) : ℂ)
        from integral_ofReal,
      show (∫ y : Plane, ((sn y * g y : ℝ) : ℂ)) = ((∫ y : Plane, sn y * g y : ℝ) : ℂ)
        from integral_ofReal]
  rw [hsplit (partialDeriv i φ) hpd_cont hsupp_pd, hsplit φ hφ.continuous hsupp,
    ibp_plane i hc_diff hφ hsupp, ibp_plane i hs_diff hφ hsupp]
  simp_rw [hpdc, hpds, mul_assoc, integral_const_mul]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

lemma partialDeriv_regField {s : ℝ} (hs : s ≤ 0) {U : SchwartzMap Plane ℝ →L[ℝ] ℝ}
    {Uhat : Plane → ℂ} (hU : HasSobolevFourier s U Uhat) (i : Fin 2) (x₀ : Plane)
    {lam η : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) (hη : 0 < η) (x : Plane) :
    partialDeriv i (regField U x₀ h0 hη) x =
      -U (((partialDeriv_isTestFunction (Ω := Set.univ) i ⟨scaledTestFn_smooth x₀ lam η x,
          scaledTestFn_hasCompactSupport x₀ h0 hη x, Set.subset_univ _⟩).2.1).toSchwartzMap
        (contDiff_partialDeriv i (scaledTestFn_smooth x₀ lam η x))) := by
  let K : Plane → ℂ := fun ζ => dilateHat x₀ lam Uhat ζ * rhoHat (η • ζ)
  rcases dilateHat_integrable x₀ h0 h1 hU.1 hU.2.1 hs with ⟨hd_meas, hd_int⟩
  have hK_meas : AEStronglyMeasurable K volume :=
    hd_meas.mul (rhoHat.continuous.comp (continuous_id.const_smul η)).aestronglyMeasurable
  have hK0 : Integrable (fun ζ => ‖K ζ‖) volume := by
    simpa only [K, pow_zero, mul_one] using rapid_decay_mul_rhoHat hd_meas hd_int hη 0
  have hK1 : Integrable (fun ζ => ‖K ζ‖ * ‖ζ‖) volume := by
    simpa only [K, pow_one] using rapid_decay_mul_rhoHat hd_meas hd_int hη 1
  have hdf := hasFDerivAt_fourierSynth hK_meas hK0 hK1 x
  have hre_eq : regField U x₀ h0 hη = fun y => (fourierSynth K y).re := by
    ext y; simpa using congr_arg Complex.re (regField_eq_fourierSynth hU x₀ h0 hη y)
  have hdf_re : HasFDerivAt (regField U x₀ h0 hη) (Complex.reCLM.comp
      (∑ j : Fin 2, fourierSynth (fun ζ => K ζ * (2 * Real.pi * Complex.I * (ζ j : ℂ))) x •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj j)))) x := by
    rw [hre_eq]; exact Complex.reCLM.hasFDerivAt.comp x hdf
  have hlhs : partialDeriv i (regField U x₀ h0 hη) x =
      (fourierSynth (fun ζ => K ζ * (2 * Real.pi * Complex.I * (ζ i : ℂ))) x).re := by
    simp only [partialDeriv, hdf_re.fderiv, ContinuousLinearMap.comp_apply,
      sum_apply, smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, Complex.reCLM_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  let ψ := ((partialDeriv_isTestFunction (Ω := Set.univ) i ⟨scaledTestFn_smooth x₀ lam η x,
    scaledTestFn_hasCompactSupport x₀ h0 hη x, Set.subset_univ _⟩).2.1).toSchwartzMap
    (contDiff_partialDeriv i (scaledTestFn_smooth x₀ lam η x))
  have hrhs : (U ψ : ℂ) =
      -fourierSynth (fun ζ => K ζ * (2 * Real.pi * Complex.I * (ζ i : ℂ))) x := by
    rw [hU.2.2]
    have hcoe : (fun y : Plane => ((ψ y : ℝ) : ℂ)) =
        fun y => (partialDeriv i (scaledTestFn x₀ lam η x) y : ℂ) := rfl
    rw [hcoe]
    have hscale : ∀ ξ, FourierTransform.fourierInv
        (fun y : Plane => (scaledTestFn x₀ lam η x y : ℂ)) ξ =
        (lam : ℂ) * FourierTransform.fourierInv
          (fun y : Plane => (scaledKernelFn x₀ lam η x y : ℂ)) ξ := by
      intro ξ
      rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
      congr 1; ext y
      simp only [scaledTestFn, scaledKernelFn, Circle.smul_def, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_inv]
      have hl : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
      change ↑(Real.fourierChar (inner ℝ y ξ)) * (((lam : ℂ)⁻¹ ^ 2) * _) =
        (lam : ℂ) * (↑(Real.fourierChar (inner ℝ y ξ)) * (((lam : ℂ)⁻¹ ^ 3) * _))
      have hpow : (lam : ℂ) * (lam : ℂ)⁻¹ ^ 3 = (lam : ℂ)⁻¹ ^ 2 := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
      calc ↑(Real.fourierChar (inner ℝ y ξ)) * ((lam : ℂ)⁻¹ ^ 2 * (rhoScaled η (x - dilate x₀ lam⁻¹ y) : ℂ))
          = ↑(Real.fourierChar (inner ℝ y ξ)) * (((lam : ℂ) * (lam : ℂ)⁻¹ ^ 3) *
              (rhoScaled η (x - dilate x₀ lam⁻¹ y) : ℂ)) := by rw [hpow]
        _ = _ := by ring
    simp_rw [fourierInv_partialDeriv i (scaledTestFn_smooth x₀ lam η x)
      (scaledTestFn_hasCompactSupport x₀ h0 hη x), hscale,
      fourierInv_scaledKernelFn x₀ h0 hη x]
    rw [fourierSynth, ← integral_neg]
    have hch := integral_comp_dilate 0 (inv_pos.mpr h0) (fun ξ : Plane =>
      Uhat ξ * (-(2 * Real.pi * Complex.I * (ξ i : ℂ)) *
        ((lam : ℂ) * (((lam⁻¹ : ℝ) : ℂ) * ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ ξ)) *
          rhoHat (η • (lam • ξ)) * ↑(Real.fourierChar (inner ℝ x (lam • ξ)))))))
    simp only [dilate, sub_zero, zero_add, inv_inv, Complex.real_smul, Complex.ofReal_pow] at hch
    have hl : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0.ne'
    have hch' : (∫ ξ : Plane, Uhat ξ * (-(2 * Real.pi * Complex.I * (ξ i : ℂ)) *
        ((lam : ℂ) * (((lam⁻¹ : ℝ) : ℂ) * ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ ξ)) *
          rhoHat (η • (lam • ξ)) * ↑(Real.fourierChar (inner ℝ x (lam • ξ))))))) =
        ((lam : ℂ)⁻¹ ^ 2) * ∫ ζ : Plane, Uhat (lam⁻¹ • ζ) *
          (-(2 * Real.pi * Complex.I * ((lam⁻¹ • ζ) i : ℂ)) *
            ((lam : ℂ) * (((lam⁻¹ : ℝ) : ℂ) *
              ↑(Real.fourierChar ((1 - lam) * inner ℝ x₀ (lam⁻¹ • ζ))) *
              rhoHat (η • (lam • (lam⁻¹ • ζ))) *
              ↑(Real.fourierChar (inner ℝ x (lam • (lam⁻¹ • ζ))))))) := by
      have hmul := congr_arg (fun z : ℂ => ((lam : ℂ)⁻¹ ^ 2) * z) hch
      have hci : (lam : ℂ)⁻¹ ^ 2 * (lam : ℂ) ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hl, one_pow]
      rw [← mul_assoc, hci, one_mul] at hmul
      exact hmul.symm
    rw [hch', ← integral_const_mul]
    congr 1; ext ζ
    simp only [smul_smul, mul_inv_cancel₀ h0.ne', one_smul, K, dilateHat,
      PiLp.smul_apply, smul_eq_mul]
    push_cast
    field_simp [hl]
  have hre := congr_arg Complex.re hrhs
  simp only [Complex.ofReal_re, Complex.neg_re] at hre
  linarith

/-! ### Section 6: Norm bounds and proof of the main theorem -/

lemma hsDomainNorm_sub_le {Ω : Set Plane} {s : ℝ} {u₁ u₂ : TestFunction Ω → ℝ}
    {U₁ U₂ : SchwartzMap Plane ℝ →L[ℝ] ℝ} {H₁ H₂ : Plane → ℂ}
    (h₁ : HasSobolevFourier s U₁ H₁) (h₂ : HasSobolevFourier s U₂ H₂)
    (hr₁ : restrictToDomain Ω U₁ = u₁) (hr₂ : restrictToDomain Ω U₂ = u₂) :
    hsDomainNorm Ω s (u₁ - u₂) ≤
      Real.sqrt (∫ ξ : Plane, besselWeight s ξ * ‖H₁ ξ - H₂ ξ‖ ^ 2) := by
  have hsub : HasSobolevFourier s (U₁ - U₂) (fun ξ => H₁ ξ - H₂ ξ) := by
    refine ⟨h₁.1.sub h₂.1, ?_, ?_⟩
    · refine ((h₁.2.1.add h₂.2.1).const_mul 2).mono'
        ((besselWeight_continuous s).aestronglyMeasurable.mul ((h₁.1.sub h₂.1).norm.pow 2))
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (besselWeight_pos s ξ).le (sq_nonneg _))]
      have htri := norm_sub_le (H₁ ξ) (H₂ ξ)
      have hsq : ‖H₁ ξ - H₂ ξ‖ ^ 2 ≤ 2 * (‖H₁ ξ‖ ^ 2 + ‖H₂ ξ‖ ^ 2) := by
        have : ‖H₁ ξ - H₂ ξ‖ ^ 2 ≤ (‖H₁ ξ‖ + ‖H₂ ξ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖H₁ ξ‖ - ‖H₂ ξ‖)]
      calc besselWeight s ξ * ‖H₁ ξ - H₂ ξ‖ ^ 2
          ≤ besselWeight s ξ * (2 * (‖H₁ ξ‖ ^ 2 + ‖H₂ ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (besselWeight_pos s ξ).le
        _ = 2 * (besselWeight s ξ * ‖H₁ ξ‖ ^ 2 + besselWeight s ξ * ‖H₂ ξ‖ ^ 2) := by ring
    · intro ψ
      have hint : ∀ {H : Plane → ℂ}, AEStronglyMeasurable H volume →
          Integrable (fun ξ => besselWeight s ξ * ‖H ξ‖ ^ 2) volume →
          Integrable (fun ξ => H ξ *
            FourierTransform.fourierInv (fun x : Plane => (ψ x : ℂ)) ξ) volume := by
        intro H hm hi
        let fψ : SchwartzMap Plane ℂ := FourierTransform.fourierInv (toComplexSchwartz ψ)
        have h1 : MemLp (fun ξ => besselWeight (s / 2) ξ * ‖H ξ‖) 2 volume := by
          refine (memLp_two_iff_integrable_sq
            ((besselWeight_continuous (s / 2)).aestronglyMeasurable.mul hm.norm)).mpr ?_
          refine hi.congr (Filter.Eventually.of_forall fun ξ => ?_)
          change besselWeight s ξ * ‖H ξ‖ ^ 2 = (besselWeight (s / 2) ξ * ‖H ξ‖) ^ 2
          rw [mul_pow, sq (besselWeight (s / 2) ξ), ← besselWeight_add, add_halves]
        obtain ⟨N, hN⟩ : ∃ N : ℕ, -(s / 2) ≤ (N : ℝ) := exists_nat_ge (-(s / 2))
        have h2 : MemLp (fun ξ => besselWeight (-(s / 2)) ξ * ‖fψ ξ‖) 2 volume := by
          have hm2 : AEStronglyMeasurable (fun ξ => besselWeight (-(s / 2)) ξ * ‖fψ ξ‖) volume :=
            ((besselWeight_continuous (-(s / 2))).mul fψ.continuous.norm).aestronglyMeasurable
          refine (memLp_two_iff_integrable_sq hm2).mpr ?_
          have hfi : Integrable (fun ξ => (1 + ‖ξ‖ ^ (2 * N)) ^ 2 * ‖fψ ξ‖ ^ 2) volume := by
            have ha := (memLp_two_iff_integrable_sq_norm fψ.continuous.aestronglyMeasurable).mp (fψ.memLp 2 volume)
            rcases fψ.toBoundedContinuousFunction.isBounded_range.exists_norm_le with ⟨B, hB⟩
            have hb : Integrable (fun ξ => ‖ξ‖ ^ (4 * N) * ‖fψ ξ‖ ^ 2) volume :=
              ((fψ.integrable_pow_mul volume (4 * N)).mul_const (max B 0)).mono'
                (((continuous_norm.pow (4 * N)).mul (fψ.continuous.norm.pow 2)).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun ξ => by
                  rw [Real.norm_of_nonneg (by positivity), sq, ← mul_assoc]
                  exact mul_le_mul_of_nonneg_left ((hB _ ⟨ξ, rfl⟩).trans (le_max_left _ _))
                    (by positivity))
            refine ((ha.add hb).const_mul 2).mono'
              ((((continuous_const.add (continuous_norm.pow (2 * N))).pow 2).mul
                (fψ.continuous.norm.pow 2)).aestronglyMeasurable)
              (Filter.Eventually.of_forall fun ξ => by
                rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
                have hle : (1 + ‖ξ‖ ^ (2 * N)) ^ 2 ≤ 2 * (1 + ‖ξ‖ ^ (4 * N)) := by
                  have hp : (‖ξ‖ ^ (2 * N)) ^ 2 = ‖ξ‖ ^ (4 * N) := by
                    rw [← pow_mul]; congr 1; ring
                  nlinarith [sq_nonneg (1 - ‖ξ‖ ^ (2 * N))]
                calc (1 + ‖ξ‖ ^ (2 * N)) ^ 2 * ‖fψ ξ‖ ^ 2
                    ≤ 2 * (1 + ‖ξ‖ ^ (4 * N)) * ‖fψ ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
                  _ = 2 * (‖fψ ξ‖ ^ 2 + ‖ξ‖ ^ (4 * N) * ‖fψ ξ‖ ^ 2) := by ring)
          let A : ℝ := (2 * (1 + (2 * Real.pi) ^ 2)) ^ N
          refine (hfi.const_mul (A ^ 2)).mono' (hm2.pow 2)
            (Filter.Eventually.of_forall fun ξ => ?_)
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have hle : besselWeight (-(s / 2)) ξ ≤ A * (1 + ‖ξ‖ ^ (2 * N)) := by
            have hstep1 : besselWeight (-(s / 2)) ξ ≤
                (1 + (2 * Real.pi) ^ 2) ^ N * (1 + ‖ξ‖ ^ 2) ^ N := by
              refine (Real.rpow_le_rpow_of_exponent_le
                (by nlinarith [sq_nonneg (2 * Real.pi * ‖ξ‖)]) hN).trans ?_
              rw [Real.rpow_natCast, ← mul_pow]
              exact pow_le_pow_left₀ (by positivity)
                (by nlinarith [sq_nonneg (2 * Real.pi), sq_nonneg ‖ξ‖]) N
            have hstep2 : (1 + ‖ξ‖ ^ 2) ^ N ≤ 2 ^ N * (1 + ‖ξ‖ ^ (2 * N)) := by
              by_cases hξ : ‖ξ‖ ≤ 1
              · have hξ2 : 1 + ‖ξ‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg ξ]
                refine (pow_le_pow_left₀ (by positivity) hξ2 N).trans ?_
                have hnn_p : 0 ≤ ‖ξ‖ ^ (2 * N) := pow_nonneg (norm_nonneg ξ) (2 * N)
                have h1p : 1 ≤ 1 + ‖ξ‖ ^ (2 * N) := le_add_of_nonneg_right hnn_p
                exact le_mul_of_one_le_right (by positivity) h1p
              · push Not at hξ
                calc (1 + ‖ξ‖ ^ 2) ^ N ≤ (2 * ‖ξ‖ ^ 2) ^ N :=
                      pow_le_pow_left₀ (by positivity) (by nlinarith) N
                  _ = 2 ^ N * ‖ξ‖ ^ (2 * N) := by rw [mul_pow, ← pow_mul]
                  _ ≤ 2 ^ N * (1 + ‖ξ‖ ^ (2 * N)) := by gcongr; linarith
            calc besselWeight (-(s / 2)) ξ
                ≤ (1 + (2 * Real.pi) ^ 2) ^ N * (2 ^ N * (1 + ‖ξ‖ ^ (2 * N))) :=
                  hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
              _ = A * (1 + ‖ξ‖ ^ (2 * N)) := by
                dsimp only [A]; rw [mul_pow 2 (1 + (2 * Real.pi) ^ 2) N]; ring
          have := pow_le_pow_left₀ (mul_nonneg (besselWeight_pos _ _).le (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hle (norm_nonneg (fψ ξ))) 2
          calc (besselWeight (-(s / 2)) ξ * ‖fψ ξ‖) ^ 2
              ≤ (A * (1 + ‖ξ‖ ^ (2 * N)) * ‖fψ ξ‖) ^ 2 := this
            _ = A ^ 2 * ((1 + ‖ξ‖ ^ (2 * N)) ^ 2 * ‖fψ ξ‖ ^ 2) := by ring
        refine (h1.integrable_mul h2).mono'
          (hm.mul (by rw [fourierInv_schwartz_coe]; exact fψ.continuous.aestronglyMeasurable))
          (Filter.Eventually.of_forall fun ξ => ?_)
        rw [fourierInv_schwartz_coe, norm_mul]
        have hc : besselWeight (s / 2) ξ * besselWeight (-(s / 2)) ξ = 1 := by
          rw [← besselWeight_add, add_neg_cancel]; simp [besselWeight]
        have heq : ‖H ξ‖ * ‖fψ ξ‖ =
            besselWeight (s / 2) ξ * ‖H ξ‖ * (besselWeight (-(s / 2)) ξ * ‖fψ ξ‖) := by
          calc ‖H ξ‖ * ‖fψ ξ‖ = (besselWeight (s / 2) ξ * besselWeight (-(s / 2)) ξ) *
                (‖H ξ‖ * ‖fψ ξ‖) := by rw [hc, one_mul]
            _ = _ := by ring
        exact heq.le
      simp only [sub_apply, Complex.ofReal_sub, h₁.2.2 ψ, h₂.2.2 ψ, sub_mul]
      exact (integral_sub (hint h₁.1 h₁.2.1) (hint h₂.1 h₂.2.1)).symm
  refine csInf_le ⟨0, fun t ht => by rcases ht with ⟨_, _, _, _, rfl⟩; exact Real.sqrt_nonneg _⟩ ?_
  refine ⟨U₁ - U₂, fun ξ => H₁ ξ - H₂ ξ, hsub, ?_, rfl⟩
  ext φ; simp [restrictToDomain, ← hr₁, ← hr₂]

lemma weighted_sqrt_triangle {s : ℝ} {A B C : Plane → ℂ}
    (hi1 : Integrable (fun ξ => besselWeight s ξ * ‖A ξ - B ξ‖ ^ 2) volume)
    (hi2 : Integrable (fun ξ => besselWeight s ξ * ‖B ξ - C ξ‖ ^ 2) volume)
    (hm1 : AEStronglyMeasurable (fun ξ => A ξ - B ξ) volume)
    (hm2 : AEStronglyMeasurable (fun ξ => B ξ - C ξ) volume) :
    Real.sqrt (∫ ξ, besselWeight s ξ * ‖A ξ - C ξ‖ ^ 2) ≤
      Real.sqrt (∫ ξ, besselWeight s ξ * ‖A ξ - B ξ‖ ^ 2) +
      Real.sqrt (∫ ξ, besselWeight s ξ * ‖B ξ - C ξ‖ ^ 2) := by
  let f₁ : Plane → ℂ := fun ξ => (besselWeight (s / 2) ξ : ℂ) * (A ξ - B ξ)
  let f₂ : Plane → ℂ := fun ξ => (besselWeight (s / 2) ξ : ℂ) * (B ξ - C ξ)
  have hwb : AEStronglyMeasurable (fun ξ : Plane => (besselWeight (s / 2) ξ : ℂ)) volume :=
    (Complex.continuous_ofReal.comp (besselWeight_continuous (s / 2))).aestronglyMeasurable
  have hlp1 : MemLp f₁ 2 volume := (memLp_two_iff_integrable_sq_norm (hwb.mul hm1)).mpr
    (hi1.congr (Filter.Eventually.of_forall fun ξ => by
      change besselWeight s ξ * ‖A ξ - B ξ‖ ^ 2 = ‖f₁ ξ‖ ^ 2
      simp only [f₁, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (besselWeight_pos _ _).le, mul_pow]
      congr 1; rw [sq, ← besselWeight_add, add_halves]))
  have hlp2 : MemLp f₂ 2 volume := (memLp_two_iff_integrable_sq_norm (hwb.mul hm2)).mpr
    (hi2.congr (Filter.Eventually.of_forall fun ξ => by
      change besselWeight s ξ * ‖B ξ - C ξ‖ ^ 2 = ‖f₂ ξ‖ ^ 2
      simp only [f₂, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (besselWeight_pos _ _).le, mul_pow]
      congr 1; rw [sq, ← besselWeight_add, add_halves]))
  have htoR : ∀ {f : Plane → ℂ}, MemLp f 2 volume →
      Real.sqrt (∫ ξ, ‖f ξ‖ ^ 2) = (eLpNorm f 2 volume).toReal :=
    fun hf => (eLpNorm_two_toReal_eq_sqrt hf).symm
  have hsum_eq : ∀ ξ, besselWeight s ξ * ‖A ξ - C ξ‖ ^ 2 = ‖(f₁ + f₂) ξ‖ ^ 2 := by
    intro ξ
    have : (f₁ + f₂) ξ = (besselWeight (s / 2) ξ : ℂ) * (A ξ - C ξ) := by
      simp [f₁, f₂]; ring
    rw [this, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (besselWeight_pos _ _).le, mul_pow]
    congr 1; rw [sq, ← besselWeight_add, add_halves]
  have h1_eq : ∀ ξ, besselWeight s ξ * ‖A ξ - B ξ‖ ^ 2 = ‖f₁ ξ‖ ^ 2 := by
    intro ξ
    simp only [f₁, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (besselWeight_pos _ _).le, mul_pow]
    congr 1; rw [sq, ← besselWeight_add, add_halves]
  have h2_eq : ∀ ξ, besselWeight s ξ * ‖B ξ - C ξ‖ ^ 2 = ‖f₂ ξ‖ ^ 2 := by
    intro ξ
    simp only [f₂, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (besselWeight_pos _ _).le, mul_pow]
    congr 1; rw [sq, ← besselWeight_add, add_halves]
  simp_rw [hsum_eq, h1_eq, h2_eq]
  rw [htoR (hlp1.add hlp2), htoR hlp1, htoR hlp2,
    ← ENNReal.toReal_add hlp1.2.ne hlp2.2.ne]
  exact (ENNReal.toReal_le_toReal (hlp1.add hlp2).2.ne
    (ENNReal.add_lt_top.mpr ⟨hlp1.2, hlp2.2⟩).ne).mpr
    (eLpNorm_add_le hlp1.1 hlp2.1 (by norm_num))

lemma weakDivL2Norm_sub_le {Ω : Set Plane} {u w : (TestFunction Ω → ℝ) × (TestFunction Ω → ℝ)}
    {g₁ g₂ : Plane → ℝ} (h₁ : HasWeakDiv Ω u g₁) (h₂ : HasWeakDiv Ω w g₂) :
    weakDivL2Norm Ω (u - w) ≤ l2DomainNorm Ω (g₁ - g₂) := by
  have hsub : HasWeakDiv Ω (u - w) (g₁ - g₂) := by
    refine ⟨h₁.1.sub h₂.1, fun φ hp₁ hp₂ => ?_⟩
    have hphi : MemLp φ.1 2 (volume.restrict Ω) := by
      refine (φ.2.1.continuous.memLp_of_hasCompactSupport φ.2.2.1 (μ := volume)).restrict Ω
    have hi1 : Integrable (fun x => g₁ x * φ.1 x) (volume.restrict Ω) := h₁.1.integrable_mul hphi
    have hi2 : Integrable (fun x => g₂ x * φ.1 x) (volume.restrict Ω) := h₂.1.integrable_mul hphi
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, sub_mul]
    rw [integral_sub hi1 hi2]
    linarith [h₁.2 φ hp₁ hp₂, h₂.2 φ hp₁ hp₂]
  refine csInf_le ⟨0, fun t ht => by rcases ht with ⟨_, _, rfl⟩; exact ENNReal.toReal_nonneg⟩ ?_
  exact ⟨g₁ - g₂, hsub, rfl⟩

theorem main_proof :
    ∀ (Ω : Set Plane), IsBoundedConvexPolygonalDomain Ω →
      ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
        (∀ v : (Plane → ℝ) × (Plane → ℝ),
          MemSmoothClosure Ω v.1 → MemSmoothClosure Ω v.2 →
            MemH Ω ε (pairToDistribution Ω v)) ∧
        (∀ u : (TestFunction Ω → ℝ) × (TestFunction Ω → ℝ), MemH Ω ε u →
          ∀ δ : ℝ, 0 < δ →
            ∃ v : (Plane → ℝ) × (Plane → ℝ),
              MemSmoothClosure Ω v.1 ∧ MemSmoothClosure Ω v.2 ∧
                normH Ω ε (u - pairToDistribution Ω v) < δ) := by
  intro Ω hΩ ε hε0 hε1
  rcases domain_basic hΩ with ⟨hopen, hconv, hcomp, hvol, ⟨x₀, hx₀⟩⟩
  let s : ℝ := ε - 1 / 2
  have hs : s ≤ 0 := by dsimp [s]; linarith
  refine ⟨?_, ?_⟩
  · intro v hv1 hv2
    refine ⟨smooth_memHsDomain hcomp hs hv1, smooth_memHsDomain hcomp hs hv2, ?_⟩
    rcases hv1 with ⟨V₁, hV₁, heq₁⟩
    rcases hv2 with ⟨V₂, hV₂, heq₂⟩
    exact ⟨_, smooth_hasWeakDiv hopen hcomp hvol hV₁ hV₂ heq₁ heq₂⟩
  · intro u hu δ hδ
    rcases hu with ⟨⟨U₁, ⟨H₁, hU₁⟩, hr₁⟩, ⟨U₂, ⟨H₂, hU₂⟩, hr₂⟩, ⟨g, hg⟩⟩
    let gExt : Plane → ℝ := Ω.indicator g
    have hgExt : MemLp gExt 2 volume :=
      (memLp_indicator_iff_restrict hopen.measurableSet).mpr hg.1
    have hε6 : 0 < δ / 6 := by linarith
    have hε6_sq : 0 < (δ / 6) ^ 2 := sq_pos_of_pos hε6
    have hev1 : ∀ᶠ lam : ℝ in 𝓝[<] 1,
        ∫ ξ, besselWeight s ξ * ‖dilateHat x₀ lam H₁ ξ - H₁ ξ‖ ^ 2 < (δ / 6) ^ 2 :=
      (hs_dilate_tendsto hs x₀ hU₁.1 hU₁.2.1).eventually (gt_mem_nhds hε6_sq)
    have hev2 : ∀ᶠ lam : ℝ in 𝓝[<] 1,
        ∫ ξ, besselWeight s ξ * ‖dilateHat x₀ lam H₂ ξ - H₂ ξ‖ ^ 2 < (δ / 6) ^ 2 :=
      (hs_dilate_tendsto hs x₀ hU₂.1 hU₂.2.1).eventually (gt_mem_nhds hε6_sq)
    have hev3 : ∀ᶠ lam : ℝ in 𝓝[<] 1,
        (eLpNorm (fun x => gExt (dilate x₀ lam x) - gExt x) 2 volume).toReal < δ / 6 :=
      (l2_dilate_tendsto_real x₀ hgExt).eventually (gt_mem_nhds hε6)
    have hev0 : ∀ᶠ lam : ℝ in 𝓝[<] 1, lam ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      Ioo_mem_nhdsLT (by norm_num)
    rcases ((hev0.and (hev1.and (hev2.and hev3))).exists) with
      ⟨lam, ⟨hlam_half, hlam1⟩, hdil1, hdil2, hdilg⟩
    have hlam0 : 0 < lam := by linarith
    rcases closure_thickening_subset_dilate hopen hconv hcomp hx₀ hlam0 hlam1 with
      ⟨η₀, hη₀, hthick⟩
    let gLam : Plane → ℝ := fun y => gExt (dilate x₀ lam y)
    have hgLam : MemLp gLam 2 volume := memLp_comp_dilate x₀ hlam0 hgExt
    rcases dilateHat_integrable x₀ hlam0 hlam1.le hU₁.1 hU₁.2.1 hs with ⟨hmD₁, hiD₁⟩
    rcases dilateHat_integrable x₀ hlam0 hlam1.le hU₂.1 hU₂.2.1 hs with ⟨hmD₂, hiD₂⟩
    have hmev1 : ∀ᶠ η : ℝ in 𝓝[>] 0,
        ∫ ξ, besselWeight s ξ *
          ‖dilateHat x₀ lam H₁ ξ * rhoHat (η • ξ) - dilateHat x₀ lam H₁ ξ‖ ^ 2 < (δ / 6) ^ 2 :=
      (hs_mollify_tendsto hmD₁ hiD₁).eventually (gt_mem_nhds hε6_sq)
    have hmev2 : ∀ᶠ η : ℝ in 𝓝[>] 0,
        ∫ ξ, besselWeight s ξ *
          ‖dilateHat x₀ lam H₂ ξ * rhoHat (η • ξ) - dilateHat x₀ lam H₂ ξ‖ ^ 2 < (δ / 6) ^ 2 :=
      (hs_mollify_tendsto hmD₂ hiD₂).eventually (gt_mem_nhds hε6_sq)
    rcases l2_mollify_close hgLam hε6 with ⟨η₁, hη₁, hmollg⟩
    have hmev0 : ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ Set.Ioo 0 (min η₀ η₁) :=
      Ioo_mem_nhdsGT (lt_min hη₀ hη₁)
    rcases (hmev0.and (hmev1.and hmev2)).exists with
      ⟨η, ⟨hη_pos, hη_lt⟩, hmoll1, hmoll2⟩
    have hη_le0 : η < η₀ := lt_of_lt_of_le hη_lt (min_le_left _ _)
    have hη_lt1 : η < η₁ := lt_of_lt_of_le hη_lt (min_le_right _ _)
    let V₁ : Plane → ℝ := regField U₁ x₀ hlam0 hη_pos
    let V₂ : Plane → ℝ := regField U₂ x₀ hlam0 hη_pos
    have hV₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V₁ :=
      regField_contDiff hs hU₁ x₀ hlam0 hlam1.le hη_pos
    have hV₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V₂ :=
      regField_contDiff hs hU₂ x₀ hlam0 hlam1.le hη_pos
    refine ⟨(V₁, V₂), ⟨V₁, hV₁, fun _ _ => rfl⟩, ⟨V₂, hV₂, fun _ _ => rfl⟩, ?_⟩
    -- 1. Bound H^s norms of both components:
    have hcomp_bound : ∀ {ui : TestFunction Ω → ℝ} {Ui : SchwartzMap Plane ℝ →L[ℝ] ℝ}
        {Hi : Plane → ℂ} (hUi : HasSobolevFourier s Ui Hi) (hri : restrictToDomain Ω Ui = ui)
        (hmDi : AEStronglyMeasurable (dilateHat x₀ lam Hi) volume)
        (hiDi : Integrable (fun ξ => besselWeight s ξ * ‖dilateHat x₀ lam Hi ξ‖ ^ 2) volume)
        (hdili : ∫ ξ, besselWeight s ξ * ‖dilateHat x₀ lam Hi ξ - Hi ξ‖ ^ 2 < (δ / 6) ^ 2)
        (hmolli : ∫ ξ, besselWeight s ξ *
          ‖dilateHat x₀ lam Hi ξ * rhoHat (η • ξ) - dilateHat x₀ lam Hi ξ‖ ^ 2 < (δ / 6) ^ 2),
        hsDomainNorm Ω s (ui - toDistribution Ω (regField Ui x₀ hlam0 hη_pos)) < δ / 3 := by
      intro ui Ui Hi hUi hri hmDi hiDi hdili hmolli
      rcases regField_hasSobolevFourier hs hUi x₀ hlam0 hlam1.le hη_pos with ⟨Ti, hTi, hrTi⟩
      have hle1 := hsDomainNorm_sub_le hUi hTi hri (hrTi Ω)
      have hquad : ∀ {P Q : Plane → ℂ}, AEStronglyMeasurable P volume →
          AEStronglyMeasurable Q volume →
          Integrable (fun ξ => besselWeight s ξ * ‖P ξ‖ ^ 2) volume →
          Integrable (fun ξ => besselWeight s ξ * ‖Q ξ‖ ^ 2) volume →
          Integrable (fun ξ => besselWeight s ξ * ‖P ξ - Q ξ‖ ^ 2) volume := by
        intro P Q hmP hmQ hiP hiQ
        refine ((hiP.add hiQ).const_mul 2).mono'
          ((besselWeight_continuous s).aestronglyMeasurable.mul ((hmP.sub hmQ).norm.pow 2))
          (Filter.Eventually.of_forall fun ξ => by
            rw [Real.norm_of_nonneg (mul_nonneg (besselWeight_pos s ξ).le (sq_nonneg _))]
            have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (P ξ) (Q ξ)) 2
            have h2 : ‖P ξ - Q ξ‖ ^ 2 ≤ 2 * (‖P ξ‖ ^ 2 + ‖Q ξ‖ ^ 2) := by
              nlinarith [sq_nonneg (‖P ξ‖ - ‖Q ξ‖)]
            calc besselWeight s ξ * ‖P ξ - Q ξ‖ ^ 2
                ≤ besselWeight s ξ * (2 * (‖P ξ‖ ^ 2 + ‖Q ξ‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left h2 (besselWeight_pos s ξ).le
              _ = 2 * (besselWeight s ξ * ‖P ξ‖ ^ 2 + besselWeight s ξ * ‖Q ξ‖ ^ 2) := by ring)
      have htri := weighted_sqrt_triangle (s := s) (A := Hi) (B := dilateHat x₀ lam Hi)
        (C := fun ξ => dilateHat x₀ lam Hi ξ * rhoHat (η • ξ))
        (hquad hUi.1 hmDi hUi.2.1 hiDi) (hquad hmDi hTi.1 hiDi hTi.2.1)
        (hUi.1.sub hmDi) (hmDi.sub hTi.1)
      have hs1 : Real.sqrt (∫ ξ, besselWeight s ξ * ‖Hi ξ - dilateHat x₀ lam Hi ξ‖ ^ 2) <
          δ / 6 := by
        have : (fun ξ => besselWeight s ξ * ‖Hi ξ - dilateHat x₀ lam Hi ξ‖ ^ 2) =
            fun ξ => besselWeight s ξ * ‖dilateHat x₀ lam Hi ξ - Hi ξ‖ ^ 2 := by
          ext ξ; rw [norm_sub_rev]
        rw [this]; exact (Real.sqrt_lt' hε6).mpr hdili
      have hs2 : Real.sqrt (∫ ξ, besselWeight s ξ *
          ‖dilateHat x₀ lam Hi ξ - dilateHat x₀ lam Hi ξ * rhoHat (η • ξ)‖ ^ 2) < δ / 6 := by
        have : (fun ξ => besselWeight s ξ *
              ‖dilateHat x₀ lam Hi ξ - dilateHat x₀ lam Hi ξ * rhoHat (η • ξ)‖ ^ 2) =
            fun ξ => besselWeight s ξ *
              ‖dilateHat x₀ lam Hi ξ * rhoHat (η • ξ) - dilateHat x₀ lam Hi ξ‖ ^ 2 := by
          ext ξ; rw [norm_sub_rev]
        rw [this]; exact (Real.sqrt_lt' hε6).mpr hmolli
      linarith
    have hb1 : hsDomainNorm Ω s (u.1 - toDistribution Ω V₁) < δ / 3 :=
      hcomp_bound hU₁ hr₁ hmD₁ hiD₁ hdil1 hmoll1
    have hb2 : hsDomainNorm Ω s (u.2 - toDistribution Ω V₂) < δ / 3 :=
      hcomp_bound hU₂ hr₂ hmD₂ hiD₂ hdil2 hmoll2
    -- 2. Compute and bound L²(Ω) norm of divergence difference:
    have hdivV_eq : ∀ x ∈ Ω, partialDeriv 0 V₁ x + partialDeriv 1 V₂ x = mollify gLam η x := by
      intro x hx
      have hψ : IsTestFunction Ω (scaledTestFn x₀ lam η x) := by
        refine ⟨scaledTestFn_smooth x₀ lam η x,
          scaledTestFn_hasCompactSupport x₀ hlam0 hη_pos x, ?_⟩
        refine (scaledTestFn_tsupport_subset x₀ hlam0 hη_pos x).trans fun y hy => ?_
        have := hthick x (subset_closure hx) (dilate x₀ lam⁻¹ y) (hy.trans hη_le0.le)
        rwa [dilate_inv x₀ hlam0.ne'] at this
      have hp0 := partialDeriv_isTestFunction 0 hψ
      have hp1 := partialDeriv_isTestFunction 1 hψ
      rw [partialDeriv_regField hs hU₁ 0 x₀ hlam0 hlam1.le hη_pos x,
        partialDeriv_regField hs hU₂ 1 x₀ hlam0 hlam1.le hη_pos x]
      have hu1_eq : U₁ (hp0.2.1.toSchwartzMap hp0.1) = u.1 ⟨partialDeriv 0 _, hp0⟩ := by
        rw [← hr₁]; rfl
      have hu2_eq : U₂ (hp1.2.1.toSchwartzMap hp1.1) = u.2 ⟨partialDeriv 1 _, hp1⟩ := by
        rw [← hr₂]; rfl
      have hsum : -(U₁ (hp0.2.1.toSchwartzMap hp0.1)) + -(U₂ (hp1.2.1.toSchwartzMap hp1.1)) =
          ∫ y in Ω, g y * scaledTestFn x₀ lam η x y := by
        rw [hu1_eq, hu2_eq]
        linarith [hg.2 ⟨scaledTestFn x₀ lam η x, hψ⟩ hp0 hp1]
      rw [hsum]
      have hext : ∫ y in Ω, g y * scaledTestFn x₀ lam η x y =
          ∫ y : Plane, gExt y * scaledTestFn x₀ lam η x y := by
        rw [← integral_indicator hopen.measurableSet]
        congr 1; ext y
        by_cases hy : y ∈ Ω <;> simp [gExt, hy]
      rw [hext, mollify]
      have hch := integral_comp_dilate x₀ hlam0
        (fun y : Plane => gExt y * scaledTestFn x₀ lam η x y)
      simp only [smul_eq_mul] at hch
      have hch' : ∫ y : Plane, gExt y * scaledTestFn x₀ lam η x y =
          lam ^ 2 * ∫ z : Plane, gExt (dilate x₀ lam z) *
            scaledTestFn x₀ lam η x (dilate x₀ lam z) := by
        rw [hch, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam0.ne', one_pow, one_mul]
      rw [hch', ← integral_const_mul]
      congr 1; ext z
      simp only [scaledTestFn, inv_dilate x₀ hlam0.ne', gLam]
      have hcancel : lam ^ 2 * lam⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hlam0.ne', one_pow]
      calc lam ^ 2 * (gExt (dilate x₀ lam z) * (lam⁻¹ ^ 2 * rhoScaled η (x - z)))
          = (lam ^ 2 * lam⁻¹ ^ 2) * (gExt (dilate x₀ lam z) * rhoScaled η (x - z)) := by ring
        _ = gExt (dilate x₀ lam z) * rhoScaled η (x - z) := by rw [hcancel, one_mul]
    have hdivV : HasWeakDiv Ω (pairToDistribution Ω (V₁, V₂))
        (fun x => partialDeriv 0 V₁ x + partialDeriv 1 V₂ x) :=
      smooth_hasWeakDiv hopen hcomp hvol hV₁ hV₂ (fun _ _ => rfl) (fun _ _ => rfl)
    have hdiv_le := weakDivL2Norm_sub_le hg hdivV
    have hdiv_bound : l2DomainNorm Ω (g - fun x => partialDeriv 0 V₁ x + partialDeriv 1 V₂ x) <
        δ / 3 := by
      have hae : (g - fun x => partialDeriv 0 V₁ x + partialDeriv 1 V₂ x) =ᵐ[volume.restrict Ω]
          fun x => gExt x - mollify gLam η x := by
        filter_upwards [ae_restrict_mem hopen.measurableSet] with x hx
        simp [gExt, hx, hdivV_eq x hx]
      dsimp only [l2DomainNorm]
      rw [eLpNorm_congr_ae hae]
      have hres_le : eLpNorm (fun x => gExt x - mollify gLam η x) 2 (volume.restrict Ω) ≤
          eLpNorm (fun x => gExt x - mollify gLam η x) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      have hm1 := hgExt.sub hgLam
      have hm2 := hgLam.sub (mollify_memLp_and_le hgLam hη_pos).1
      have htot := hm1.add hm2
      have hdec : (fun x => gExt x - mollify gLam η x) =
          (gExt - gLam) + (gLam - mollify gLam η) := by
        ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring
      have htri : eLpNorm (fun x => gExt x - mollify gLam η x) 2 (volume.restrict Ω) ≤
          eLpNorm (fun x => gLam x - gExt x) 2 volume +
          eLpNorm (fun x => mollify gLam η x - gLam x) 2 volume := by
        refine hres_le.trans ?_
        rw [hdec]
        have hadd := eLpNorm_add_le (f := gExt - gLam) (g := gLam - mollify gLam η) (p := 2)
          hm1.1 hm2.1 (by norm_num)
        have hn1 : eLpNorm (gExt - gLam) 2 volume = eLpNorm (gLam - gExt) 2 volume := by
          rw [← neg_sub gLam gExt, eLpNorm_neg]
        have hn2 : eLpNorm (gLam - mollify gLam η) 2 volume =
            eLpNorm (mollify gLam η - gLam) 2 volume := by
          rw [← neg_sub (mollify gLam η) gLam, eLpNorm_neg]
        rw [hn1, hn2] at hadd
        exact hadd
      have hm1' := hgLam.sub hgExt
      have hm2' := (mollify_memLp_and_le hgLam hη_pos).1.sub hgLam
      have hfin : eLpNorm (fun x => gExt x - mollify gLam η x) 2 (volume.restrict Ω) ≠ ⊤ :=
        (lt_of_le_of_lt htri (ENNReal.add_lt_top.mpr ⟨hm1'.2, hm2'.2⟩)).ne
      have hleR : (eLpNorm (fun x => gExt x - mollify gLam η x) 2 (volume.restrict Ω)).toReal ≤
          (eLpNorm (gLam - gExt) 2 volume).toReal +
          (eLpNorm (mollify gLam η - gLam) 2 volume).toReal := by
        rw [← ENNReal.toReal_add hm1'.2.ne hm2'.2.ne]
        exact (ENNReal.toReal_le_toReal hfin
          (ENNReal.add_lt_top.mpr ⟨hm1'.2, hm2'.2⟩).ne).mpr htri
      change (eLpNorm (gLam - gExt) 2 volume).toReal < δ / 6 at hdilg
      have hmg : (eLpNorm (mollify gLam η - gLam) 2 volume).toReal < δ / 6 :=
        hmollg η hη_pos hη_lt1
      linarith
    dsimp only [normH, pairToDistribution, Prod.fst_sub, Prod.snd_sub]
    change weakDivL2Norm Ω (u - pairToDistribution Ω (V₁, V₂)) +
      hsDomainNorm Ω s (u.1 - toDistribution Ω V₁) +
      hsDomainNorm Ω s (u.2 - toDistribution Ω V₂) < δ
    linarith

end OMA.S_mo_218840

theorem OMA.solution : type_of% @OMA.S_mo_218840.main :=
  OMA.S_mo_218840.main_proof
