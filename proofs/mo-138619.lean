import OMAStatements.S_mo_138619

-- Problem: fourier decomposition of white noise
-- Upstream: formal-conjectures statements/mo-138619.lean:0 (declaration OMA.S_mo_138619.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_138619

open MeasureTheory ProbabilityTheory OMA.S_mo_138619
open scoped ComplexConjugate ENNReal

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {a : ℕ → Ω → ℝ}

lemma memLp_a (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (m : ℕ) : MemLp (a m) 2 μ := by
  have h : MemLp id 2 (Measure.map (a m) μ) := by
    rw [hg m]
    exact memLp_id_gaussianReal 2
  exact h.comp_of_map (hm m).aemeasurable

lemma eLpNorm_a (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (m : ℕ) :
    eLpNorm (a m) 2 μ = eLpNorm id 2 (gaussianReal 0 1) := by
  rw [← hg m, eLpNorm_map_measure aestronglyMeasurable_id (hm m).aemeasurable]
  rfl

lemma mean_a (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (m : ℕ) : ∫ ω, a m ω ∂μ = 0 := by
  have h := integral_map (μ := μ) (hm m).aemeasurable
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [hg m, integral_id_gaussianReal] at h
  exact h.symm

lemma sq_a (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (m : ℕ) :
    ∫ ω, a m ω * a m ω ∂μ = 1 := by
  have h := integral_map (μ := μ) (hm m).aemeasurable
    (f := fun x : ℝ => x * x) (by fun_prop)
  rw [← h, hg m]
  have hv := variance_eq_sub (μ := gaussianReal 0 1) (X := id) (memLp_id_gaussianReal 2)
  rw [variance_id_gaussianReal] at hv
  have h0 : ∫ x, id x ∂(gaussianReal 0 1) = 0 := integral_id_gaussianReal
  rw [h0] at hv
  simp only [Pi.pow_apply, id, pow_two, mul_zero, sub_zero, NNReal.coe_one] at hv
  exact hv.symm

lemma cov_a (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (hi : iIndepFun a μ) (m n : ℕ) :
    ∫ ω, a m ω * a n ω ∂μ = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    exact sq_a hm hg m
  · rw [IndepFun.integral_fun_mul_eq_mul_integral (hi.indepFun h)
      (hm m).aestronglyMeasurable (hm n).aestronglyMeasurable, mean_a hm hg, zero_mul]

lemma abs_cov_a (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (m n : ℕ) :
    ∫ ω, |a m ω * a n ω| ∂μ ≤ 1 := by
  have h1 : Integrable (fun ω => a m ω * a m ω) μ :=
    (memLp_a hm hg m).integrable_mul (memLp_a hm hg m)
  have h2 : Integrable (fun ω => a n ω * a n ω) μ :=
    (memLp_a hm hg n).integrable_mul (memLp_a hm hg n)
  have h3 : Integrable (fun ω => a m ω * a n ω) μ :=
    (memLp_a hm hg m).integrable_mul (memLp_a hm hg n)
  calc ∫ ω, |a m ω * a n ω| ∂μ
      ≤ ∫ ω, (a m ω * a m ω + a n ω * a n ω) / 2 ∂μ := by
        refine integral_mono h3.abs ((h1.add h2).div_const 2) (fun ω => ?_)
        show |a m ω * a n ω| ≤ (a m ω * a m ω + a n ω * a n ω) / 2
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (a m ω + a n ω), sq_nonneg (a m ω - a n ω)]
    _ = 1 := by
        rw [integral_div, integral_add h1 h2, sq_a hm hg, sq_a hm hg]
        norm_num

/-- Almost sure absolute summability at a fixed radius. -/
lemma ae_radius (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    ∀ᵐ ω ∂μ, Summable (fun m : ℕ => |a m ω| * r ^ m) := by
  have h := summable_norm_of_tsum_eLpNorm_ne_top (μ := μ) (p := 2) (by norm_num)
    (f := fun (m : ℕ) => (r ^ m) • a m)
    (fun m => ((hm m).aestronglyMeasurable).const_smul _) (by
      simp only [eLpNorm_const_smul, eLpNorm_a hm hg]
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_ne_top ?_ (memLp_id_gaussianReal 2).2.ne
      rw [tsum_enorm_ne_top_iff_summable_norm]
      exact (summable_geometric_of_lt_one h0 h1).norm)
  filter_upwards [h] with ω hω
  refine hω.congr (fun m => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg h0]
  ring

lemma ae_norm_summable (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) :
    ∀ᵐ ω ∂μ, ∀ z : ℂ, ‖z‖ < 1 → Summable (fun m : ℕ => ‖(a m ω : ℂ) * z ^ m‖) := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  have hle : ∀ k : ℕ, 1 / ((k : ℝ) + 1) ≤ 1 := fun k => by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have h : ∀ᵐ ω ∂μ, ∀ k : ℕ,
      Summable (fun m : ℕ => |a m ω| * (1 - 1 / ((k : ℝ) + 1)) ^ m) :=
    ae_all_iff.2 (fun k => ae_radius hm hg (by linarith [hle k]) (by linarith [hpos k]))
  filter_upwards [h] with ω hω z hz
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hz)
  refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_) (hω k)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  linarith

lemma measurable_series (hm : ∀ m, Measurable (a m)) (z : ℂ) :
    Measurable (series a z) := by
  unfold series
  fun_prop

lemma mean_series (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (z : ℂ) (hz : ‖z‖ < 1) :
    ∫ ω, series a z ω ∂μ = 0 := by
  have hint : ∀ m, Integrable (a m) μ := fun m => (memLp_a hm hg m).integrable (by norm_num)
  have hE : ∀ m, ∫ ω, |a m ω| ∂μ = ∫ ω, |a 0 ω| ∂μ := by
    have key : ∀ m, ∫ ω, |a m ω| ∂μ = ∫ x, |x| ∂(gaussianReal 0 1) := fun m => by
      rw [← hg m, integral_map (hm m).aemeasurable (by fun_prop)]
    intro m
    rw [key m, key 0]
  have h := hasSum_integral_of_summable_integral_norm (μ := μ)
    (F := fun (m : ℕ) ω => (a m ω : ℂ) * z ^ m)
    (fun m => (hint m).ofReal.mul_const _) (by
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, integral_mul_const, hE]
      exact (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _)
  have h0 : ∀ m : ℕ, ∫ ω, (a m ω : ℂ) * z ^ m ∂μ = 0 := fun m => by
    rw [integral_mul_const, integral_complex_ofReal, mean_a hm hg]
    simp
  simp only [h0] at h
  exact (h.unique hasSum_zero)

lemma bilinear (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (hi : iIndepFun a μ)
    (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ∫ ω, series a z ω * series a w ω ∂μ = (1 - z * w)⁻¹ := by
  have hF : ∀ (p : ℕ × ℕ) (ω : Ω), (a p.1 ω : ℂ) * z ^ p.1 * ((a p.2 ω : ℂ) * w ^ p.2)
      = ((a p.1 ω * a p.2 ω : ℝ) : ℂ) * (z ^ p.1 * w ^ p.2) := fun p ω => by
    push_cast
    ring
  have hint : ∀ p : ℕ × ℕ, Integrable (fun ω => a p.1 ω * a p.2 ω) μ := fun p =>
    (memLp_a hm hg p.1).integrable_mul (memLp_a hm hg p.2)
  have hsum : Summable (fun p : ℕ × ℕ => ‖z‖ ^ p.1 * ‖w‖ ^ p.2) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg w) hw)
      (fun m => by positivity) (fun m => by positivity)
  have h := hasSum_integral_of_summable_integral_norm (μ := μ)
    (F := fun (p : ℕ × ℕ) ω => ((a p.1 ω * a p.2 ω : ℝ) : ℂ) * (z ^ p.1 * w ^ p.2))
    (fun p => (hint p).ofReal.mul_const _) (by
      refine Summable.of_nonneg_of_le (fun p => integral_nonneg (fun ω => norm_nonneg _))
        (fun p => ?_) hsum
      simp only [norm_mul (α := ℂ), norm_pow, Complex.norm_real, Real.norm_eq_abs,
        integral_mul_const]
      exact mul_le_of_le_one_left (by positivity) (abs_cov_a hm hg p.1 p.2))
  have hval : ∀ p : ℕ × ℕ, ∫ ω, ((a p.1 ω * a p.2 ω : ℝ) : ℂ) * (z ^ p.1 * w ^ p.2) ∂μ
      = if p.1 = p.2 then (z * w) ^ p.1 else 0 := fun p => by
    rw [integral_mul_const, integral_complex_ofReal, cov_a hm hg hi]
    split_ifs with hp
    · rw [← hp, mul_pow]
      simp
    · simp
  simp only [hval] at h
  have hzw : ‖z * w‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg z) hz hw.le
  have hinj : Function.Injective (fun m : ℕ => (m, m)) := fun m n hmn => (Prod.mk.inj hmn).1
  have hdiag : HasSum (fun p : ℕ × ℕ => if p.1 = p.2 then (z * w) ^ p.1 else 0)
      (1 - z * w)⁻¹ := by
    rw [← hinj.hasSum_iff]
    · simpa [Function.comp_def] using hasSum_geometric_of_norm_lt_one hzw
    · rintro ⟨m, n⟩ hmn
      have hne : m ≠ n := fun e => hmn ⟨m, by simp [e]⟩
      simp [hne]
  rw [← h.unique hdiag]
  refine integral_congr_ae ?_
  filter_upwards [ae_norm_summable hm hg] with ω hω
  simp only [series]
  rw [tsum_mul_tsum_of_summable_norm (hω z hz) (hω w hw)]
  exact tsum_congr (fun p => hF p ω)

lemma conj_series (w : ℂ) (ω : Ω) : conj (series a w ω) = series a (conj w) ω := by
  simp only [series, Complex.conj_tsum, map_mul, map_pow, Complex.conj_ofReal]

lemma hermitian (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (hi : iIndepFun a μ)
    (z w : ℂ) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ∫ ω, series a z ω * conj (series a w ω) ∂μ = (1 - z * conj w)⁻¹ := by
  simp only [conj_series]
  exact bilinear hm hg hi z (conj w) hz (by rwa [RCLike.norm_conj])

lemma memLp_series (hm : ∀ m, Measurable (a m))
    (hg : ∀ m, Measure.map (a m) μ = gaussianReal 0 1) (hi : iIndepFun a μ)
    (z : ℂ) (hz : ‖z‖ < 1) : MemLp (series a z) 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm (measurable_series hm z).aestronglyMeasurable]
  have h := hermitian hm hg hi z z hz hz
  have hne : (1 - z * conj z)⁻¹ ≠ 0 := by
    refine inv_ne_zero (fun h0 => ?_)
    have h1 : ‖z * conj z‖ = 1 := by
      rw [← sub_eq_zero.1 h0, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h1
    nlinarith [norm_nonneg z]
  have hint : Integrable (fun ω => series a z ω * conj (series a z ω)) μ := by
    by_contra hc
    rw [integral_undef hc] at h
    exact hne h.symm
  refine hint.norm.congr (Filter.Eventually.of_forall (fun ω => ?_))
  simp only [norm_mul, RCLike.norm_conj, pow_two]

end

end OMA.P_mo_138619

open OMA.P_mo_138619 in
theorem OMA.solution : type_of% @OMA.S_mo_138619.main := by
  intro Ω _ μ _ a hm hg hi
  refine ⟨?_, fun z hz => ⟨memLp_series hm hg hi z hz, mean_series hm hg z hz⟩,
    fun z w hz hw => ⟨hermitian hm hg hi z w hz hw, bilinear hm hg hi z w hz hw⟩⟩
  filter_upwards [ae_norm_summable hm hg] with ω hω z hz
  exact (hω z hz).of_norm