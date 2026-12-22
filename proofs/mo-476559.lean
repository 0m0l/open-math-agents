import OMAStatements.S_mo_476559
import Mathlib
-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ENNReal NNReal

namespace OMA.X307C

open OMA.S_mo_476559

section Fields

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ}

lemma restrict_meas (hXm : Measurable X) (s : Finset ι) :
    Measurable (fun ω => s.restrict (X ω)) :=
  measurable_pi_lambda _ (fun i => (measurable_pi_apply (i : ι)).comp hXm)

lemma field_meas (hXm : Measurable X) {u : Ω → ℝ} (hu : field X u) : Measurable u := by
  obtain ⟨s, L, rfl⟩ := hu
  exact L.continuous.measurable.comp (restrict_meas hXm s)

lemma field_gauss (hX : IsGaussianProcess (fun i ω => X ω i) μ) {u : Ω → ℝ} (hu : field X u) :
    HasGaussianLaw u μ := by
  obtain ⟨s, L, rfl⟩ := hu
  exact (hX.hasGaussianLaw s).map_fun L

lemma field_neg {u : Ω → ℝ} (hu : field X u) : field X (fun ω => -u ω) := by
  obtain ⟨s, L, rfl⟩ := hu
  exact ⟨s, -L, rfl⟩

lemma field_exp_int (hX : IsGaussianProcess (fun i ω => X ω i) μ) (hXm : Measurable X)
    {u : Ω → ℝ} (hu : field X u) (t : ℝ) : Integrable (fun ω => Real.exp (t * u ω)) μ := by
  have hmap := (field_gauss hX hu).map_eq_gaussianReal
  have h1 : Integrable (fun x => Real.exp (t * x)) (μ.map u) := by
    rw [hmap]; exact integrable_exp_mul_gaussianReal t
  exact (integrable_map_measure (by fun_prop) (field_meas hXm hu).aemeasurable).1 h1

lemma exp_two_abs_le (x : ℝ) : Real.exp (2 * |x|) ≤ Real.exp (2 * x) + Real.exp (-2 * x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-2 * x)]
  · rw [abs_of_nonpos h]; have : 2 * -x = -2 * x := by ring
    rw [this]; linarith [Real.exp_pos (2 * x)]

lemma key_bound (x y : ℝ) (hy : 0 ≤ y) :
    Real.exp |x| * y ≤ Real.exp (2 * x) + Real.exp (-2 * x) + y ^ 2 := by
  have h1 : Real.exp |x| * y ≤ Real.exp |x| ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (Real.exp |x| - y), Real.exp_pos |x|]
  have h2 : Real.exp |x| ^ 2 = Real.exp (2 * |x|) := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith [exp_two_abs_le x]

lemma exponent_le (n : ℕ) :
    (2 : ℝ≥0∞) ≤ (∑ _j : Fin n, ((2 * n : ℝ≥0∞))⁻¹)⁻¹ := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast h.ne'
    have hnt : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have e : (n : ℝ≥0∞) * (2 * (n : ℝ≥0∞))⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.mul_inv (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ 0))
        (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)), ← mul_assoc,
        mul_comm (n : ℝ≥0∞), mul_assoc, ENNReal.mul_inv_cancel hn0 hnt, mul_one]
    rw [e, inv_inv]

lemma mono_memLp (hX : IsGaussianProcess (fun i ω => X ω i) μ) (n : ℕ) (f : Fin n → Ω → ℝ)
    (hf : ∀ j, field X (f j)) : MemLp (fun ω => ((∏ j, f j ω : ℝ) : ℂ)) 2 μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have h1 : MemLp (fun ω => ∏ j, f j ω) ((∑ _j : Fin n, ((2 * n : ℝ≥0∞))⁻¹)⁻¹) μ :=
    MemLp.prod' (fun j _ => (field_gauss hX (hf j)).memLp
      (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n)))
  exact (h1.mono_exponent (exponent_le n)).ofReal

end Fields

end OMA.X307C

namespace OMA.X307C
open OMA.S_mo_476559 Filter Topology

section Dens

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ}

lemma pow_orth (hX : IsGaussianProcess (fun i ω => X ω i) μ) {u : Ω → ℝ} (hu : field X u)
    (g : Lp ℂ 2 μ) (hg : ∀ k, ∀ v ∈ monomials μ X k, ⟪v, g⟫_ℂ = 0) (k : ℕ) :
    ∫ ω, ((u ω : ℂ)) ^ k * g ω ∂μ = 0 := by
  have hm := mono_memLp hX k (fun _ => u) (fun _ => hu)
  have hv : hm.toLp _ ∈ monomials μ X k := ⟨fun _ => u, fun _ => hu, hm.coeFn_toLp⟩
  have h0 := hg k _ hv
  rw [MeasureTheory.L2.inner_def] at h0
  rw [← h0]
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with ω hω
  rw [hω]
  simp [Finset.prod_const, mul_comm]

lemma exp_orth (hX : IsGaussianProcess (fun i ω => X ω i) μ) (hXm : Measurable X)
    {u : Ω → ℝ} (hu : field X u)
    (g : Lp ℂ 2 μ) (hg : ∀ k, ∀ v ∈ monomials μ X k, ⟪v, g⟫_ℂ = 0) :
    ∫ ω, Complex.exp ((u ω : ℂ) * Complex.I) * g ω ∂μ = 0 := by
  have hum := field_meas hXm hu
  set B : Ω → ℝ := fun ω => Real.exp (2 * u ω) + Real.exp (-2 * u ω) + ‖g ω‖ ^ 2 with hBdef
  have hB : Integrable B μ :=
    ((field_exp_int hX hXm hu 2).add (field_exp_int hX hXm hu (-2))).add
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g))
  have hgm := Lp.aestronglyMeasurable g
  have hum' : AEStronglyMeasurable (fun ω => (u ω : ℂ)) μ :=
    (Complex.measurable_ofReal.comp hum).aestronglyMeasurable
  have hpow : ∀ n : ℕ, Integrable (fun ω => (u ω : ℂ) ^ n * g ω) μ := by
    intro n
    refine Integrable.mono' (hB.const_mul (n.factorial : ℝ)) ((hum'.pow n).mul hgm) ?_
    refine Eventually.of_forall (fun ω => ?_)
    have h1 : |u ω| ^ n ≤ n.factorial * Real.exp |u ω| := by
      have := Real.pow_div_factorial_le_exp _ (abs_nonneg (u ω)) n
      rw [div_le_iff₀ (by exact_mod_cast n.factorial_pos : (0 : ℝ) < n.factorial)] at this
      linarith
    have h2 := key_bound (u ω) ‖g ω‖ (norm_nonneg _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    calc |u ω| ^ n * ‖g ω‖ ≤ (n.factorial * Real.exp |u ω|) * ‖g ω‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = n.factorial * (Real.exp |u ω| * ‖g ω‖) := by ring
      _ ≤ n.factorial * B ω := mul_le_mul_of_nonneg_left h2 (by positivity)
  set F : ℕ → Ω → ℂ := fun N ω =>
    (∑ n ∈ Finset.range N, ((u ω : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)) * g ω with hF
  have hF0 : ∀ N, ∫ ω, F N ω ∂μ = 0 := by
    intro N
    have e : F N = fun ω => ∑ n ∈ Finset.range N,
        (Complex.I ^ n / (n.factorial : ℂ)) * ((u ω : ℂ) ^ n * g ω) := by
      funext ω
      simp only [hF, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [mul_pow]; ring
    rw [e, integral_finsetSum _ (fun n _ => (hpow n).const_mul _)]
    refine Finset.sum_eq_zero (fun n _ => ?_)
    rw [integral_const_mul, pow_orth hX hu g hg n, mul_zero]
  have hsum_le : ∀ (N : ℕ) (ω : Ω), ‖∑ n ∈ Finset.range N,
      ((u ω : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)‖ ≤ Real.exp |u ω| := by
    intro N ω
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (abs_nonneg (u ω)) N)
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [norm_div, norm_pow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Complex.norm_natCast]
  have hlim := tendsto_integral_of_dominated_convergence B (F := F)
    (f := fun ω => Complex.exp ((u ω : ℂ) * Complex.I) * g ω)
    (fun N => by
      refine AEStronglyMeasurable.mul ?_ hgm
      exact (by fun_prop : Measurable fun ω => ∑ n ∈ Finset.range N,
        ((u ω : ℂ) * Complex.I) ^ n / (n.factorial : ℂ)).aestronglyMeasurable)
    hB
    (fun N => Eventually.of_forall (fun ω => by
      rw [hF]; dsimp only
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hsum_le N ω) (norm_nonneg _)).trans
        (key_bound (u ω) ‖g ω‖ (norm_nonneg _))))
    (Eventually.of_forall (fun ω => by
      have := (NormedSpace.expSeries_div_hasSum_exp ((u ω : ℂ) * Complex.I)).tendsto_sum_nat
      rw [← Complex.exp_eq_exp_ℂ] at this
      exact this.mul_const (g ω)))
  simp only [hF0] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds)


lemma toNNReal_sub_neg (r : ℝ) : ((r.toNNReal : ℝ) - ((-r).toNNReal : ℝ)) = r := by
  rcases le_total 0 r with h | h
  · rw [Real.coe_toNNReal _ h, Real.toNNReal_of_nonpos (by linarith)]; simp
  · rw [Real.toNNReal_of_nonpos h, Real.coe_toNNReal _ (by linarith)]; simp

lemma real_zero (hX : IsGaussianProcess (fun i ω => X ω i) μ) (hXm : Measurable X)
    (hA : ∀ A, MeasurableSet A → ∃ B : Set (ι → ℝ), MeasurableSet B ∧ X ⁻¹' B = A)
    {h : Ω → ℝ} (hi : Integrable h μ)
    (hh : ∀ u, field X u → ∫ ω, Complex.exp ((u ω : ℂ) * Complex.I) * (h ω : ℂ) ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  set h' := hi.aestronglyMeasurable.mk h with hh'def
  have hh' : h =ᵐ[μ] h' := hi.aestronglyMeasurable.ae_eq_mk
  have h'm : Measurable h' := hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  suffices h' =ᵐ[μ] 0 from hh'.trans this
  have hi' : Integrable h' μ := hi.congr hh'
  have hh2 : ∀ u, field X u →
      ∫ ω, Complex.exp ((u ω : ℂ) * Complex.I) * (h' ω : ℂ) ∂μ = 0 := by
    intro u hu
    rw [← hh u hu]
    refine integral_congr_ae ?_
    filter_upwards [hh'] with ω hω
    rw [hω]
  clear_value h'
  clear hh hh' hi hh'def
  set fp : Ω → ℝ≥0 := fun ω => (h' ω).toNNReal with hfp
  set fm : Ω → ℝ≥0 := fun ω => (-h' ω).toNNReal with hfm
  have fpm : Measurable fp := h'm.real_toNNReal
  have fmm : Measurable fm := h'm.neg.real_toNNReal
  set νp := μ.withDensity (fun ω => (fp ω : ℝ≥0∞)) with hνp
  set νm := μ.withDensity (fun ω => (fm ω : ℝ≥0∞)) with hνm
  have : IsFiniteMeasure νp := isFiniteMeasure_withDensity_ofReal hi'.hasFiniteIntegral
  have : IsFiniteMeasure νm := isFiniteMeasure_withDensity_ofReal hi'.neg.hasFiniteIntegral
  have hint : ∀ (f : Ω → ℝ≥0), Measurable f → (∀ ω, (f ω : ℝ) ≤ |h' ω|) →
      ∀ (s : Finset ι) (L : StrongDual ℝ (s → ℝ)), Integrable (fun ω =>
        f ω • Complex.exp ((L (s.restrict (X ω)) : ℂ) * Complex.I)) μ := by
    intro f hf hfb s L
    refine Integrable.mono' hi'.norm ?_ (Eventually.of_forall (fun ω => ?_))
    · have := restrict_meas hXm s
      exact (by fun_prop : Measurable fun ω =>
        f ω • Complex.exp ((L (s.restrict (X ω)) : ℂ) * Complex.I)).aestronglyMeasurable
    · rw [NNReal.smul_def, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (NNReal.coe_nonneg _)]
      exact hfb ω
  have key : ∀ s : Finset ι, νp.map (fun ω => s.restrict (X ω)) =
      νm.map (fun ω => s.restrict (X ω)) := by
    intro s
    have hsm := restrict_meas hXm s
    apply Measure.ext_of_charFunDual
    funext L
    rw [charFunDual_apply, charFunDual_apply,
      integral_map hsm.aemeasurable (by fun_prop), integral_map hsm.aemeasurable (by fun_prop),
      hνp, hνm, integral_withDensity_eq_integral_smul fpm,
      integral_withDensity_eq_integral_smul fmm]
    rw [← sub_eq_zero, ← integral_sub (hint fp fpm (fun ω => by simp [hfp, le_abs_self]) s L)
      (hint fm fmm (fun ω => by simp [hfm, neg_le_abs]) s L)]
    rw [← hh2 (fun ω => L (s.restrict (X ω))) ⟨s, L, rfl⟩]
    refine integral_congr_ae (Eventually.of_forall (fun ω => ?_))
    simp only [hfp, hfm, NNReal.smul_def, Complex.real_smul]
    rw [← sub_mul, ← Complex.ofReal_sub, toNNReal_sub_neg, mul_comm]
  have hmapX : νp.map X = νm.map X := by
    refine ext_of_generate_finite (measurableCylinders fun _ : ι => ℝ)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro A hA
      obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders A).1 hA
      rw [Measure.map_apply hXm (hS.cylinder), Measure.map_apply hXm (hS.cylinder)]
      have e1 : (νp.map (fun ω => s.restrict (X ω))) S =
          (νm.map (fun ω => s.restrict (X ω))) S := by rw [key s]
      rw [Measure.map_apply (restrict_meas hXm s) hS,
        Measure.map_apply (restrict_meas hXm s) hS] at e1
      exact e1
    · rw [Measure.map_apply hXm MeasurableSet.univ, Measure.map_apply hXm MeasurableSet.univ]
      have e1 : (νp.map (fun ω => (∅ : Finset ι).restrict (X ω))) Set.univ =
          (νm.map (fun ω => (∅ : Finset ι).restrict (X ω))) Set.univ := by rw [key ∅]
      rw [Measure.map_apply (restrict_meas hXm ∅) MeasurableSet.univ,
        Measure.map_apply (restrict_meas hXm ∅) MeasurableSet.univ] at e1
      exact e1
  have hν : νp = νm := by
    ext A hAm
    obtain ⟨B, hB, rfl⟩ := hA A hAm
    rw [← Measure.map_apply hXm hB, ← Measure.map_apply hXm hB, hmapX]
  rw [hνp, hνm, withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)] at hν
  filter_upwards [hν] with ω hω
  have e : fp ω = fm ω := by exact_mod_cast hω
  have := toNNReal_sub_neg (h' ω)
  simp only [hfp, hfm] at e
  rw [e, sub_self] at this
  exact this.symm


lemma re_zero (hX : IsGaussianProcess (fun i ω => X ω i) μ) (hXm : Measurable X)
    (hA : ∀ A, MeasurableSet A → ∃ B : Set (ι → ℝ), MeasurableSet B ∧ X ⁻¹' B = A)
    (g : Lp ℂ 2 μ) (hg : ∀ k, ∀ v ∈ monomials μ X k, ⟪v, g⟫_ℂ = 0) :
    (fun ω => (g ω).re) =ᵐ[μ] 0 := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hgi : Integrable g μ :=
    memLp_one_iff_integrable.1 ((Lp.memLp g).mono_exponent (by norm_num))
  have hgm := Lp.aestronglyMeasurable g
  have hint1 : ∀ u, field X u →
      Integrable (fun ω => Complex.exp ((u ω : ℂ) * Complex.I) * g ω) μ := by
    intro u hu
    have hum := field_meas hXm hu
    refine Integrable.mono' hgi.norm (AEStronglyMeasurable.mul (by fun_prop) hgm)
      (Eventually.of_forall (fun ω => ?_))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hint2 : ∀ u, field X u →
      Integrable (fun ω => Complex.exp ((u ω : ℂ) * Complex.I) * (starRingEnd ℂ) (g ω)) μ := by
    intro u hu
    have hum := field_meas hXm hu
    refine Integrable.mono' hgi.norm (AEStronglyMeasurable.mul (by fun_prop)
      (Complex.continuous_conj.comp_aestronglyMeasurable hgm))
      (Eventually.of_forall (fun ω => ?_))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_conj]
  refine real_zero hX hXm hA (h := fun ω => (g ω).re) hgi.re (fun u hu => ?_)
  have e1 := exp_orth hX hXm hu g hg
  have e2 := exp_orth hX hXm (field_neg hu) g hg
  have e3 : ∫ ω, Complex.exp ((u ω : ℂ) * Complex.I) * (starRingEnd ℂ) (g ω) ∂μ = 0 := by
    have := congrArg (starRingEnd ℂ) e2
    rw [map_zero, ← integral_conj] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall (fun ω => ?_))
    simp only
    rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 2
    push_cast
    ring
  calc ∫ ω, Complex.exp ((u ω : ℂ) * Complex.I) * (((g ω).re : ℝ) : ℂ) ∂μ
      = ∫ ω, (Complex.exp ((u ω : ℂ) * Complex.I) * g ω +
          Complex.exp ((u ω : ℂ) * Complex.I) * (starRingEnd ℂ) (g ω)) / 2 ∂μ := by
        refine integral_congr_ae (Eventually.of_forall (fun ω => ?_))
        simp only
        rw [Complex.re_eq_add_conj]
        ring
    _ = 0 := by
        rw [integral_div, integral_add (hint1 u hu) (hint2 u hu), e1, e3]
        simp

lemma lp_zero (hX : IsGaussianProcess (fun i ω => X ω i) μ) (hXm : Measurable X)
    (hA : ∀ A, MeasurableSet A → ∃ B : Set (ι → ℝ), MeasurableSet B ∧ X ⁻¹' B = A)
    (g : Lp ℂ 2 μ) (hg : ∀ k, ∀ v ∈ monomials μ X k, ⟪v, g⟫_ℂ = 0) : g = 0 := by
  have h1 := re_zero hX hXm hA g hg
  have hg2 : ∀ k, ∀ v ∈ monomials μ X k, ⟪v, Complex.I • g⟫_ℂ = 0 := fun k v hv => by
    rw [inner_smul_right, hg k v hv, mul_zero]
  have h2 := re_zero hX hXm hA (Complex.I • g) hg2
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [h1, h2, Lp.coeFn_smul Complex.I g] with ω e1 e2 e3
  rw [e3] at e2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Complex.mul_re, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, neg_eq_zero] at e1 e2
  exact Complex.ext (by simpa using e1) (by simpa using e2)

end Dens

end OMA.X307C

namespace OMA.X307C
open OMA.S_mo_476559

section Final

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ι → ℝ}

lemma below_closed (n : ℕ) : IsClosed (below μ X n : Set (Lp ℂ 2 μ)) :=
  Submodule.isClosed_topologicalClosure _

instance below_complete (n : ℕ) : CompleteSpace (below μ X n) :=
  (below_closed n).completeSpace_coe

instance sector_complete (n : ℕ) : CompleteSpace (sector μ X n) :=
  ((Submodule.isClosed_orthogonal _).inter (below_closed (n + 1))).completeSpace_coe

lemma below_mono {k n : ℕ} (h : k ≤ n) : below μ X k ≤ below μ X n := by
  refine Submodule.topologicalClosure_mono (Submodule.span_mono (fun x hx => ?_))
  simp only [Set.mem_iUnion] at hx ⊢
  obtain ⟨j, hj, hx⟩ := hx
  exact ⟨j, by omega, hx⟩

lemma mono_mem_below {n : ℕ} {v : Lp ℂ 2 μ} (hv : v ∈ monomials μ X n) :
    v ∈ below μ X (n + 1) :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_iUnion₂.2 ⟨n, Nat.lt_succ_self n, hv⟩))

lemma below_le_iSup (n : ℕ) : below μ X n ≤ ⨆ i, sector μ X i := by
  induction n with
  | zero =>
    have : below μ X 0 = ⊥ := by simp [below]
    rw [this]; exact bot_le
  | succ n ih =>
    intro x hx
    have hx' : x = (below μ X n).starProjection x + (x - (below μ X n).starProjection x) := by
      abel
    rw [hx']
    refine Submodule.add_mem _ (ih (Submodule.starProjection_apply_mem _ x)) ?_
    refine Submodule.mem_iSup_of_mem n ⟨Submodule.sub_starProjection_mem_orthogonal x, ?_⟩
    exact Submodule.sub_mem _ hx
      (below_mono (Nat.le_succ n) (Submodule.starProjection_apply_mem _ x))

theorem sol : ∀ {Ω ι : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ι → ℝ),
    m = MeasurableSpace.comap X inferInstance →
    IsGaussianProcess (fun i ω => X ω i) μ →
    IsHilbertSum ℂ (fun n => ↥(sector μ X n)) (fun n => (sector μ X n).subtypeₗᵢ) ∧
    ∀ n (f : Fin n → Ω → ℝ), (∀ j, field X (f j)) →
      ∃ v w : Lp ℂ 2 μ, (∀ σ : Equiv.Perm (Fin n),
        ∀ᵐ ω ∂μ, v ω = ((∏ j, f (σ j) ω : ℝ) : ℂ)) ∧
        w ∈ sector μ X n ∧ v - w ∈ below μ X n := by
  intro Ω ι m μ X hm hX
  have hXm : Measurable X := by rw [measurable_iff_comap_le, hm]
  have hA : ∀ A, MeasurableSet A → ∃ B : Set (ι → ℝ), MeasurableSet B ∧ X ⁻¹' B = A := by
    intro A hAm
    rw [hm] at hAm
    exact hAm
  refine ⟨?_, ?_⟩
  · refine IsHilbertSum.mkInternal _ ?_ ?_
    · refine orthogonalFamily_iff_pairwise.2 (fun i j hij => ?_)
      have hlt : ∀ i j, i < j → sector μ X i ⟂ sector μ X j := by
        intro i j h
        refine (Submodule.isOrtho_orthogonal_right (below μ X j)).mono ?_ ?_
        · exact le_trans inf_le_right (below_mono h)
        · exact inf_le_left
      rcases lt_or_gt_of_ne hij with h | h
      · exact hlt i j h
      · exact (hlt j i h).symm
    · set K : Submodule ℂ (Lp ℂ 2 μ) := Submodule.span ℂ (⋃ k, monomials μ X k) with hK
      have hKo : Kᗮ = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro g hgK
        refine lp_zero hX hXm hA g (fun k v hv => ?_)
        exact Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_iUnion.2 ⟨k, hv⟩)) hgK
      have hKt : K.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.2 hKo
      rw [← hKt]
      refine Submodule.topologicalClosure_mono (Submodule.span_le.2 (fun v hv => ?_))
      obtain ⟨k, hv⟩ := Set.mem_iUnion.1 hv
      exact below_le_iSup (k + 1) (mono_mem_below hv)
  · intro n f hf
    have hmem := mono_memLp hX n f hf
    set v := hmem.toLp _ with hvdef
    have hvm : v ∈ monomials μ X n := ⟨f, hf, hmem.coeFn_toLp⟩
    refine ⟨v, v - (below μ X n).starProjection v, fun σ => ?_, ?_, ?_⟩
    · filter_upwards [hmem.coeFn_toLp] with ω hω
      rw [hω]
      congr 1
      exact (Equiv.prod_comp σ (fun j => f j ω)).symm
    · exact ⟨Submodule.sub_starProjection_mem_orthogonal v, Submodule.sub_mem _
        (mono_mem_below hvm)
        (below_mono (Nat.le_succ n) (Submodule.starProjection_apply_mem _ v))⟩
    · rw [sub_sub_cancel]
      exact Submodule.starProjection_apply_mem _ v

end Final

end OMA.X307C

theorem OMA.solution : type_of% @OMA.S_mo_476559.main := OMA.X307C.sol
