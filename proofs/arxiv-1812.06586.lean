import OMAStatements.S_arxiv_1812_06586

namespace OMA.Arxiv1812

open OMA.S_arxiv_1812_06586 MeasureTheory AddCircle Filter
open scoped ENNReal Topology InnerProductSpace ComplexConjugate

noncomputable section

private abbrev C1 := OMA.S_arxiv_1812_06586.Circle
private abbrev μ : Measure C1 := OMA.S_arxiv_1812_06586.circleMeasure
private abbrev L2 := Lp ℂ 2 μ

private lemma norm_fourier_eq_one (n : ℤ) (t : C1) :
    ‖(fourier (T := (1 : ℝ)) n t : ℂ)‖ = 1 :=
  Circle.norm_coe _

private lemma star_mul_self_eq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Complex.sq_norm, Complex.normSq_apply]
  · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

private lemma mul_star_self_eq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]
  exact star_mul_self_eq z

private lemma memLp_fourier_infty (n : ℤ) :
    MemLp (fun t : C1 => (fourier (T := (1 : ℝ)) n t : ℂ)) ∞ μ :=
  memLp_top_of_bound (fourier (T := (1 : ℝ)) n).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun t => (norm_fourier_eq_one n t).le)

private lemma memLp_fourier_mul {f : C1 → ℂ} (hf : MemLp f 2 μ) (n : ℤ) :
    MemLp (fun t => fourier (T := (1 : ℝ)) n t * f t) 2 μ :=
  hf.mul (memLp_fourier_infty n)

private lemma memLp_two_of_memLp_infty {f : C1 → ℂ} (hf : MemLp f ∞ μ) :
    MemLp f 2 μ :=
  hf.mono_exponent le_top

private lemma memLp_two_mul_of_memLp_infty {φ f : C1 → ℂ}
    (hφ : MemLp φ ∞ μ) (hf : MemLp f 2 μ) :
    MemLp (fun t => φ t * f t) 2 μ :=
  hf.mul hφ

private lemma memLp_star_iff {f : C1 → ℂ} {p : ℝ≥0∞} :
    MemLp (fun t => star (f t)) p μ ↔ MemLp f p μ := by
  have h : ∀ (g : C1 → ℂ), MemLp g p μ → MemLp (fun t => star (g t)) p μ := by
    intro g hg
    refine ⟨hg.aestronglyMeasurable.star, ?_⟩
    have heq : eLpNorm (fun t => star (g t)) p μ ≤ eLpNorm g p μ :=
      eLpNorm_mono_ae (ae_of_all _ fun t => by simp)
    exact lt_of_le_of_lt heq hg.eLpNorm_lt_top
  refine ⟨fun hs => ?_, h f⟩
  have := h (fun t => star (f t)) hs
  simpa using this

private lemma fourierCoeff_fourier_mul (f : C1 → ℂ) (k n : ℤ) :
    fourierCoeff (fun t : C1 => fourier (T := (1 : ℝ)) k t * f t) n = fourierCoeff f (n - k) := by
  simp only [fourierCoeff, smul_eq_mul]
  congr 1; ext t
  rw [← mul_assoc, ← fourier_add]
  have h : (-n + k : ℤ) = -(n - k) := by ring
  rw [h]

private lemma fourierCoeff_star (f : C1 → ℂ) (n : ℤ) :
    fourierCoeff (fun t : C1 => star (f t)) n = star (fourierCoeff f (-n)) := by
  simp only [fourierCoeff, smul_eq_mul, Complex.star_def]
  rw [← integral_conj]
  congr 1; ext t
  simp [mul_comm]

private lemma fourierCoeff_const (c : ℂ) (n : ℤ) :
    fourierCoeff (fun _ : C1 => c) n = if n = 0 then c else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [fourierCoeff, smul_eq_mul]
  · have h : fourierCoeff (fun _ : C1 => c) n =
        c * fourierCoeff (T := (1 : ℝ)) (fourier 0) n := by
      simp [fourierCoeff, smul_eq_mul, integral_const_mul, mul_comm]
    rw [h, fourierCoeff_fourier, Pi.single_apply, if_neg hn, if_neg hn, mul_zero]

private lemma fourierCoeff_add_fun {f g : C1 → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (n : ℤ) :
    fourierCoeff (fun t => f t + g t) n = fourierCoeff f n + fourierCoeff g n :=
  congrFun (fourierCoeff.add hf hg) n

private lemma fourierCoeff_sub_fun {f g : C1 → ℂ}
    (hf : Integrable f μ) (hg : Integrable g μ) (n : ℤ) :
    fourierCoeff (fun t => f t - g t) n = fourierCoeff f n - fourierCoeff g n := by
  simp only [fourierCoeff, smul_eq_mul]
  simp_rw [mul_sub]
  exact integral_sub
    (hf.bdd_mul (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
      (ae_of_all _ fun t => (norm_fourier_eq_one (-n) t).le))
    (hg.bdd_mul (fourier (T := (1 : ℝ)) (-n)).continuous.aestronglyMeasurable
      (ae_of_all _ fun t => (norm_fourier_eq_one (-n) t).le))

private lemma fourierCoeff_const_mul (c : ℂ) (f : C1 → ℂ) (n : ℤ) :
    fourierCoeff (fun t : C1 => c * f t) n = c * fourierCoeff f n := by
  simp only [fourierCoeff, smul_eq_mul]
  simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]
  exact integral_const_mul c _

private lemma norm_fourierCoeff_le {f : C1 → ℂ} (_hf : Integrable f μ) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ ∫ t, ‖f t‖ ∂μ := by
  simp only [fourierCoeff, smul_eq_mul]
  calc
    ‖∫ t, fourier (T := (1 : ℝ)) (-n) t * f t ∂μ‖
        ≤ ∫ t, ‖fourier (T := (1 : ℝ)) (-n) t * f t‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = ∫ t, ‖f t‖ ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only
      rw [norm_mul, norm_fourier_eq_one, one_mul]

private lemma eLpNorm_two_sq_eq_integral {f : C1 → ℂ} (hf : MemLp f 2 μ) :
    ∫ t, ‖f t‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  have h1 : ‖hf.toLp f‖ ^ 2 = RCLike.re ⟪hf.toLp f, hf.toLp f⟫_ℂ := norm_sq_eq_re_inner _
  rw [h1, L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht
  simp [ht, ← Complex.ofReal_pow]

private lemma eLpNorm_two_eq_one_iff {f : C1 → ℂ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ = 1 ↔ ∫ t, ‖f t‖ ^ 2 ∂μ = 1 := by
  rw [eLpNorm_two_sq_eq_integral hf]
  have hnn : 0 ≤ ‖hf.toLp f‖ := norm_nonneg _
  have hn : ‖hf.toLp f‖ = (eLpNorm f 2 μ).toReal := Lp.norm_toLp f hf
  constructor
  · intro h
    rw [hn, h, ENNReal.toReal_one, one_pow]
  · intro h
    have h1 : ‖hf.toLp f‖ = 1 := by nlinarith
    rw [hn] at h1
    exact (ENNReal.toReal_eq_one_iff _).mp h1

private lemma exists_seq_tendsto_of_mem_closure {E : Type*} [MetricSpace E] {s : Set E}
    {x : E} (hx : x ∈ closure s) :
    ∃ seq : ℕ → E, (∀ j, seq j ∈ s) ∧ Tendsto seq atTop (nhds x) := by
  have h : ∀ j : ℕ, ∃ y ∈ s, dist y x < (1 : ℝ) / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hx (1 / ((j : ℝ) + 1)) (by positivity)
    exact ⟨y, hy, by rwa [dist_comm]⟩
  choose seq hmem hdist using h
  refine ⟨seq, hmem, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun j hj => ?_⟩
  have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    exact_mod_cast Nat.succ_le_succ hj
  exact (hdist j).trans_le hle |>.trans hN

private lemma ae_eq_zero_of_forall_fourierCoeff_eq_zero {g : C1 → ℂ}
    (hg : Integrable g μ) (hcoeff : ∀ n : ℤ, fourierCoeff g n = 0) :
    ∀ᵐ t ∂μ, g t = 0 := by
  have hspan : ∀ φ ∈ Submodule.span ℂ
      (Set.range (fun n : ℤ => (fourier (T := (1 : ℝ)) n : C(C1, ℂ)))),
      ∫ t, (φ : C1 → ℂ) t * g t ∂μ = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨n, rfl⟩
      have h := hcoeff (-n)
      simpa [fourierCoeff, smul_eq_mul] using h
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
      rw [integral_add
        (hg.bdd_mul x.continuous.aestronglyMeasurable (ae_of_all _ fun t => x.norm_coe_le_norm t))
        (hg.bdd_mul y.continuous.aestronglyMeasurable (ae_of_all _ fun t => y.norm_coe_le_norm t)),
        hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hx, mul_zero]
  let L0 : C(C1, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun φ => ∫ t, φ t * g t ∂μ
      map_add' := fun x y => by
        simp only [ContinuousMap.coe_add, Pi.add_apply, add_mul]
        exact integral_add
          (hg.bdd_mul x.continuous.aestronglyMeasurable (ae_of_all _ fun t => x.norm_coe_le_norm t))
          (hg.bdd_mul y.continuous.aestronglyMeasurable (ae_of_all _ fun t => y.norm_coe_le_norm t))
      map_smul' := fun c x => by
        simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact integral_const_mul _ _ }
  let L : C(C1, ℂ) →L[ℂ] ℂ := L0.mkContinuous (∫ t, ‖g t‖ ∂μ) fun φ => by
    change ‖∫ t, φ t * g t ∂μ‖ ≤ (∫ t, ‖g t‖ ∂μ) * ‖φ‖
    calc
      ‖∫ t, φ t * g t ∂μ‖ ≤ ∫ t, ‖φ t * g t‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖φ‖ * ‖g t‖ ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _)
          (hg.norm.const_mul ‖φ‖) (ae_of_all _ fun t => ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm t) (norm_nonneg _)
      _ = (∫ t, ‖g t‖ ∂μ) * ‖φ‖ := by
        rw [integral_const_mul, mul_comm]
  have hcont : ∀ φ : C(C1, ℂ), ∫ t, φ t * g t ∂μ = 0 := by
    intro φ
    have hcl : φ ∈ (Submodule.span ℂ
        (Set.range (fun n : ℤ => (fourier (T := (1 : ℝ)) n : C(C1, ℂ))))).topologicalClosure := by
      rw [span_fourier_closure_eq_top]
      trivial
    have hmem : L φ ∈ ({0} : Set ℂ) := by
      refine (isClosed_singleton (x := (0 : ℂ))).preimage L.continuous |>.closure_subset_iff.mpr ?_ hcl
      intro x hx
      exact hspan x hx
    exact Set.mem_singleton_iff.mp hmem
  let ψ : C1 → ℂ := fun t => star (g t) / (‖g t‖ : ℂ)
  have hψ_meas : AEStronglyMeasurable ψ μ :=
    (hg.aestronglyMeasurable.star.aemeasurable.div
      (Complex.continuous_ofReal.measurable.comp_aemeasurable hg.aemeasurable.norm)).aestronglyMeasurable
  have hψ_bdd : ∀ t, ‖ψ t‖ ≤ 1 := by
    intro t
    by_cases hgt : g t = 0
    · simp [ψ, hgt]
    · simp [ψ, div_self (norm_ne_zero_iff.mpr hgt)]
  have hψ_mem : MemLp ψ 2 μ :=
    memLp_two_of_memLp_infty (memLp_top_of_bound hψ_meas 1 (ae_of_all _ hψ_bdd))
  have hdense : DenseRange (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ : C(C1, ℂ) → Lp ℂ 2 μ) :=
    ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num)
  obtain ⟨yseq, hyseq_mem, hyseq_ten⟩ := exists_seq_tendsto_of_mem_closure (hdense (hψ_mem.toLp ψ))
  choose seq hseq_eq using hyseq_mem
  have hseq : Tendsto (fun k => ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ (seq k)) atTop (nhds (hψ_mem.toLp ψ)) :=
    hyseq_ten.congr fun k => (hseq_eq k).symm
  have htm : TendstoInMeasure μ
      (fun k => (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ (seq k) : C1 → ℂ))
      atTop (hψ_mem.toLp ψ : C1 → ℂ) :=
    tendstoInMeasure_of_tendsto_Lp hseq
  obtain ⟨ns, _, hns⟩ := htm.exists_seq_tendsto_ae
  let clamp : C(ℂ, ℂ) :=
    { toFun := fun z => ((max (1 : ℝ) ‖z‖)⁻¹ : ℝ) • z
      continuous_toFun :=
        ((continuous_const.max continuous_norm).inv₀ fun z =>
          (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne').smul continuous_id }
  have hclamp_bdd : ∀ z : ℂ, ‖clamp z‖ ≤ 1 := by
    intro z
    simp only [clamp, ContinuousMap.coe_mk, norm_smul, Real.norm_eq_abs]
    have hpos : 0 < max (1 : ℝ) ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    rw [abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right 1 _
  have hclamp_id : ∀ z : ℂ, ‖z‖ ≤ 1 → clamp z = z := by
    intro z hz
    simp [clamp, max_eq_left hz]
  have hint_zero : ∀ k, ∫ t, clamp (seq k t) * g t ∂μ = 0 :=
    fun k => hcont (clamp.comp (seq k))
  have hcoe_all : ∀ᵐ t ∂μ, ∀ k,
      (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ (seq (ns k)) : C1 → ℂ) t = seq (ns k) t :=
    ae_all_iff.mpr fun k => ContinuousMap.coeFn_toAEEqFun μ (seq (ns k))
  have hlim : Tendsto (fun k => ∫ t, clamp (seq (ns k) t) * g t ∂μ)
      atTop (nhds (∫ t, (‖g t‖ : ℂ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun t => ‖g t‖)
      (fun k => (hg.bdd_mul ((clamp.comp (seq (ns k))).continuous.aestronglyMeasurable)
        (ae_of_all _ fun t => hclamp_bdd _)).aestronglyMeasurable)
      hg.norm (fun k => ae_of_all _ fun t => ?_) ?_
    · rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right (hclamp_bdd (seq (ns k) t)) (norm_nonneg (g t))
    · filter_upwards [hψ_mem.coeFn_toLp, hns, hcoe_all] with t htψ htns hcoek
      have hseq_tend : Tendsto (fun k => seq (ns k) t) atTop (nhds (ψ t)) := by
        have htns' : Tendsto (fun k =>
            (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ (seq (ns k)) : C1 → ℂ) t)
            atTop (nhds (ψ t)) := htψ ▸ htns
        exact htns'.congr (fun k => hcoek k)
      have hcl_tend : Tendsto (fun k => clamp (seq (ns k) t)) atTop (nhds (clamp (ψ t))) :=
        (clamp.continuous.tendsto _).comp hseq_tend
      have hmul_tend : Tendsto (fun k => clamp (seq (ns k) t) * g t) atTop (nhds (clamp (ψ t) * g t)) :=
        hcl_tend.mul_const (g t)
      have hval : clamp (ψ t) * g t = (‖g t‖ : ℂ) := by
        rw [hclamp_id (ψ t) (hψ_bdd t)]
        by_cases hgt : g t = 0
        · simp [ψ, hgt]
        · simp only [ψ]
          rw [div_mul_eq_mul_div, star_mul_self_eq, sq,
            Complex.ofReal_mul, mul_div_cancel_right₀ _
              (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hgt))]
      exact hval ▸ hmul_tend
  have hzero_int : ∫ t, (‖g t‖ : ℂ) ∂μ = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun k => (hint_zero (ns k)).symm))
  have hzero_re : ∫ t, ‖g t‖ ∂μ = 0 := by
    have h1 := integral_re (𝕜 := ℂ) hg.norm.ofReal
    have h2 : (∫ t, ((‖g t‖ : ℝ) : ℂ) ∂μ).re = 0 := congr_arg Complex.re hzero_int
    simpa [h2] using h1
  have hnorm_ae : (fun t => ‖g t‖) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun t => norm_nonneg _) hg.norm).mp hzero_re
  filter_upwards [hnorm_ae] with t ht
  exact norm_eq_zero.mp ht

private lemma inner_L2_fourierLp (n : ℤ) (v : L2) :
    ⟪fourierLp (T := (1 : ℝ)) 2 n, v⟫_ℂ = fourierCoeff (v : C1 → ℂ) n := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, coe_fourierBasis]

private lemma fourierCoeff_mul_eq_zero_of_InHardyTwo {f g : C1 → ℂ}
    (hf : InHardyTwo f) (hg : InHardyTwo g) {n : ℤ} (hn : n < 0) :
    fourierCoeff (fun t => f t * g t) n = 0 := by
  let fn : C1 → ℂ := fun t => fourier (T := (1 : ℝ)) n t * star (f t)
  have hfn : MemLp fn 2 μ := memLp_fourier_mul (memLp_star_iff.mpr hf.1) n
  have hsum : HasSum (fun k : ℤ => fourierCoeff g k • fourierLp (T := (1 : ℝ)) 2 k) (hg.1.toLp g) := by
    have h1 := hasSum_fourier_series_L2 (hg.1.toLp g)
    refine h1.congr_fun fun k => ?_
    rw [fourierCoeff_congr_ae hg.1.coeFn_toLp]
  let L : L2 →L[ℂ] ℂ := innerSL ℂ (hfn.toLp fn)
  have hLsum : HasSum (fun k : ℤ => fourierCoeff g k * ⟪hfn.toLp fn, fourierLp (T := (1 : ℝ)) 2 k⟫_ℂ)
      ⟪hfn.toLp fn, hg.1.toLp g⟫_ℂ := by
    have := L.hasSum hsum
    simpa [L, smul_eq_mul, inner_smul_right] using this
  have hzero_term : ∀ k : ℤ, fourierCoeff g k * ⟪hfn.toLp fn, fourierLp (T := (1 : ℝ)) 2 k⟫_ℂ = 0 := by
    intro k
    by_cases hk : k < 0
    · rw [hg.2 k hk, zero_mul]
    · have hk0 : 0 ≤ k := not_lt.mp hk
      have hinner : ⟪hfn.toLp fn, fourierLp (T := (1 : ℝ)) 2 k⟫_ℂ = 0 := by
        rw [L2.inner_def]
        have heq : ∫ t, ⟪(hfn.toLp fn : C1 → ℂ) t, (fourierLp (T := (1 : ℝ)) 2 k : C1 → ℂ) t⟫_ℂ ∂μ =
            fourierCoeff f (n - k) := by
          simp only [fourierCoeff, smul_eq_mul]
          refine integral_congr_ae ?_
          filter_upwards [hfn.coeFn_toLp, coeFn_fourierLp (T := (1 : ℝ)) 2 k] with t ht1 ht2
          rw [ht1, ht2]
          simp only [fn, RCLike.inner_apply, starRingEnd_apply, star_mul', star_star]
          have hfn_eq : star (fourier (T := (1 : ℝ)) n t : ℂ) = (fourier (T := (1 : ℝ)) (-n) t : ℂ) := by
            simp
          rw [hfn_eq, ← mul_assoc, ← fourier_add]
          have hpow : (k + -n : ℤ) = -(n - k) := by ring
          rw [hpow]
        exact heq.trans (hf.2 (n - k) (by omega))
      rw [hinner, mul_zero]
  have h0 : ⟪hfn.toLp fn, hg.1.toLp g⟫_ℂ = 0 :=
    ((hLsum.congr_fun fun k => (hzero_term k).symm).unique hasSum_zero)
  have hfg : fourierCoeff (fun t => f t * g t) n = ⟪hfn.toLp fn, hg.1.toLp g⟫_ℂ := by
    rw [L2.inner_def]
    simp only [fourierCoeff, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [hfn.coeFn_toLp, hg.1.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2]
    simp only [fn, RCLike.inner_apply, starRingEnd_apply, star_mul', star_star, fourier_neg]
    ring
  rw [hfg, h0]

private lemma inHardyTwo_mul_of_memLp_infty {f g : C1 → ℂ}
    (hf : InHardyTwo f) (hf_inf : MemLp f ∞ μ) (hg : InHardyTwo g) :
    InHardyTwo (fun t => f t * g t) :=
  ⟨memLp_two_mul_of_memLp_infty hf_inf hg.1, fun _ hn => fourierCoeff_mul_eq_zero_of_InHardyTwo hf hg hn⟩

private lemma inHardyTwo_add {f g : C1 → ℂ} (hf : InHardyTwo f) (hg : InHardyTwo g) :
    InHardyTwo (fun t => f t + g t) := by
  refine ⟨hf.1.add hg.1, fun n hn => ?_⟩
  rw [fourierCoeff_add_fun (hf.1.integrable one_le_two) (hg.1.integrable one_le_two) n,
    hf.2 n hn, hg.2 n hn, add_zero]

private lemma inHardyTwo_sub {f g : C1 → ℂ} (hf : InHardyTwo f) (hg : InHardyTwo g) :
    InHardyTwo (fun t => f t - g t) := by
  refine ⟨hf.1.sub hg.1, fun n hn => ?_⟩
  rw [fourierCoeff_sub_fun (hf.1.integrable one_le_two) (hg.1.integrable one_le_two) n,
    hf.2 n hn, hg.2 n hn, sub_zero]

private lemma inHardyTwo_const_mul (c : ℂ) {f : C1 → ℂ} (hf : InHardyTwo f) :
    InHardyTwo (fun t => c * f t) := by
  refine ⟨hf.1.const_mul c, fun n hn => ?_⟩
  rw [fourierCoeff_const_mul, hf.2 n hn, mul_zero]

private lemma inHardyTwo_congr_ae {f g : C1 → ℂ} (hf : InHardyTwo f)
    (hae : ∀ᵐ t ∂μ, f t = g t) : InHardyTwo g := by
  refine ⟨hf.1.ae_eq hae, fun n hn => ?_⟩
  rw [← fourierCoeff_congr_ae hae]
  exact hf.2 n hn

private def AnalyticPoly (p : C1 → ℂ) : Prop :=
  p ∈ Submodule.span ℂ (Set.range (fun n : ℕ => fun t : C1 => (fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ)))

private lemma AnalyticPoly.memLp_infty {p : C1 → ℂ} (hp : AnalyticPoly p) : MemLp p ∞ μ := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩
    exact memLp_fourier_infty n
  | zero => exact MemLp.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.const_smul c

private lemma AnalyticPoly.inHardyTwo {p : C1 → ℂ} (hp : AnalyticPoly p) : InHardyTwo p := by
  refine ⟨memLp_two_of_memLp_infty hp.memLp_infty, ?_⟩
  induction hp using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩
    intro m hm
    rw [fourierCoeff_fourier, Pi.single_apply, if_neg (by omega)]
  | zero => intro m _; simp [fourierCoeff]
  | add x y hxp hyp hx hy =>
    intro m hm
    have hx2 : MemLp x 2 μ := memLp_two_of_memLp_infty (AnalyticPoly.memLp_infty hxp)
    have hy2 : MemLp y 2 μ := memLp_two_of_memLp_infty (AnalyticPoly.memLp_infty hyp)
    change fourierCoeff (fun t => x t + y t) m = 0
    rw [fourierCoeff_add_fun (hx2.integrable one_le_two) (hy2.integrable one_le_two),
      hx m hm, hy m hm, add_zero]
  | smul c x _ hx =>
    intro m hm
    change fourierCoeff (fun t => c * x t) m = 0
    rw [fourierCoeff_const_mul, hx m hm, mul_zero]

private def shiftLM (m : ℤ) : L2 →ₗ[ℂ] L2 where
  toFun v := (memLp_fourier_mul (Lp.memLp v) m).toLp (fun t => fourier (T := (1 : ℝ)) m t * v t)
  map_add' v w := Lp.ext <| by
    filter_upwards [(memLp_fourier_mul (Lp.memLp v) m).coeFn_toLp,
      (memLp_fourier_mul (Lp.memLp w) m).coeFn_toLp,
      (memLp_fourier_mul (Lp.memLp (v + w)) m).coeFn_toLp,
      Lp.coeFn_add v w,
      Lp.coeFn_add
        ((memLp_fourier_mul (Lp.memLp v) m).toLp (fun t => fourier (T := (1 : ℝ)) m t * v t))
        ((memLp_fourier_mul (Lp.memLp w) m).toLp (fun t => fourier (T := (1 : ℝ)) m t * w t))]
      with t h1 h2 h3 h4 h5
    rw [h3, h5, Pi.add_apply, h1, h2, h4, Pi.add_apply, mul_add]
  map_smul' c v := Lp.ext <| by
    filter_upwards [(memLp_fourier_mul (Lp.memLp v) m).coeFn_toLp,
      (memLp_fourier_mul (Lp.memLp (c • v)) m).coeFn_toLp,
      Lp.coeFn_smul c v,
      Lp.coeFn_smul c
        ((memLp_fourier_mul (Lp.memLp v) m).toLp (fun t => fourier (T := (1 : ℝ)) m t * v t))]
      with t h1 h2 h3 h4
    dsimp only [RingHom.id_apply]
    rw [h2, h4, Pi.smul_apply, smul_eq_mul, h1, h3, Pi.smul_apply, smul_eq_mul,
      mul_left_comm]

private def shiftLI (m : ℤ) : L2 →ₗᵢ[ℂ] L2 where
  toLinearMap := shiftLM m
  norm_map' v := by
    change ‖(memLp_fourier_mul (Lp.memLp v) m).toLp (fun t => fourier (T := (1 : ℝ)) m t * v t)‖ = ‖v‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine le_antisymm ?_ ?_
    · refine eLpNorm_mono_ae (ae_of_all _ fun t => ?_)
      rw [norm_mul, norm_fourier_eq_one, one_mul]
    · refine eLpNorm_mono_ae (ae_of_all _ fun t => ?_)
      rw [norm_mul, norm_fourier_eq_one, one_mul]

private lemma shiftLI_coe_ae (m : ℤ) (v : L2) :
    (shiftLI m v : C1 → ℂ) =ᵐ[μ] fun t => fourier (T := (1 : ℝ)) m t * v t :=
  (memLp_fourier_mul (Lp.memLp v) m).coeFn_toLp

private lemma shiftLI_comp (m k : ℤ) (v : L2) :
    shiftLI m (shiftLI k v) = shiftLI (m + k) v := Lp.ext <| by
  filter_upwards [shiftLI_coe_ae m (shiftLI k v), shiftLI_coe_ae k v,
    shiftLI_coe_ae (m + k) v] with t h1 h2 h3
  rw [h1, h2, h3, fourier_add, mul_assoc]

private lemma mem_span_shift_exists_poly {h : C1 → ℂ} (hh : MemLp h 2 μ) {v : L2}
    (hv : v ∈ Submodule.span ℂ (Set.range (fun n : ℕ => shiftLI (n : ℤ) (hh.toLp h)))) :
    ∃ p : C1 → ℂ, AnalyticPoly p ∧ ∀ᵐ t ∂μ, v t = p t * h t := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩
    refine ⟨fun t => fourier (T := (1 : ℝ)) (n : ℤ) t, Submodule.subset_span ⟨n, rfl⟩, ?_⟩
    filter_upwards [shiftLI_coe_ae (n : ℤ) (hh.toLp h), hh.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2]
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with t ht
    rw [ht]; simp
  | add x y _ _ hx hy =>
    rcases hx with ⟨px, hpx, hxa⟩
    rcases hy with ⟨py, hpy, hya⟩
    refine ⟨px + py, Submodule.add_mem _ hpx hpy, ?_⟩
    filter_upwards [Lp.coeFn_add x y, hxa, hya] with t hxy hx1 hy1
    rw [hxy, Pi.add_apply, hx1, hy1]
    change _ = (px t + py t) * h t
    ring
  | smul c x _ hx =>
    rcases hx with ⟨px, hpx, hxa⟩
    refine ⟨c • px, Submodule.smul_mem _ c hpx, ?_⟩
    filter_upwards [Lp.coeFn_smul c x, hxa] with t hcx hx1
    rw [hcx, Pi.smul_apply, smul_eq_mul, hx1]
    change _ = (c * px t) * h t
    ring

private lemma beurling_projection {h : C1 → ℂ} (hh : InHardyTwo h)
    (hnz : ¬ ∀ᵐ t ∂μ, h t = 0) :
    (∀ᵐ t ∂μ, h t ≠ 0) ∧
    (¬ HasNonconstantInnerFactor h →
      fourierLp (T := (1 : ℝ)) 2 0 ∈
        (Submodule.span ℂ (Set.range (fun n : ℕ => shiftLI (n : ℤ) (hh.1.toLp h)))).topologicalClosure) := by
  have hex : ∃ n : ℕ, fourierCoeff h n ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hall : ∀ n : ℤ, fourierCoeff h n = 0 := by
      intro n
      rcases lt_or_ge n 0 with hn | hn
      · exact hh.2 n hn
      · lift n to ℕ using hn
        exact hnone n
    have hrepr : fourierBasis.repr (hh.1.toLp h) = 0 := by
      ext n
      rw [fourierBasis_repr, fourierCoeff_congr_ae hh.1.coeFn_toLp, hall n]
      rfl
    have hLp0 : hh.1.toLp h = 0 := fourierBasis.repr.injective (by simp [hrepr])
    apply hnz
    filter_upwards [hh.1.coeFn_toLp, Lp.coeFn_zero ℂ 2 μ] with t ht1 ht2
    rw [← ht1, hLp0, ht2, Pi.zero_apply]
  classical
  let k : ℕ := Nat.find hex
  have hk_ne : fourierCoeff h k ≠ 0 := Nat.find_spec hex
  have hk_min : ∀ m : ℕ, m < k → fourierCoeff h m = 0 := fun m hm =>
    not_not.mp (Nat.find_min hex hm)
  let h₀ : C1 → ℂ := fun t => fourier (T := (1 : ℝ)) (-k : ℤ) t * h t
  have hh₀_mem : MemLp h₀ 2 μ := memLp_fourier_mul hh.1 (-k : ℤ)
  have hh₀ : InHardyTwo h₀ := by
    refine ⟨hh₀_mem, fun m hm => ?_⟩
    rw [fourierCoeff_fourier_mul]
    rcases lt_or_ge (m - (-k : ℤ)) 0 with hlt | hge
    · exact hh.2 _ hlt
    · have hlt_k : (m - (-k : ℤ)) < k := by omega
      lift (m - (-k : ℤ)) to ℕ using hge with d hd
      exact hk_min d (by omega)
  have hh₀_zero : fourierCoeff h₀ 0 ≠ 0 := by
    dsimp only [h₀]
    rw [fourierCoeff_fourier_mul]
    simpa using hk_ne
  let gen : ℕ → L2 := fun n => shiftLI (n : ℤ) (hh₀_mem.toLp h₀)
  let S₀ : Submodule ℂ L2 := Submodule.span ℂ (Set.range gen)
  let S₁ : Submodule ℂ L2 := Submodule.span ℂ (Set.range (fun n : ℕ => gen (n + 1)))
  let M : Submodule ℂ L2 := S₀.topologicalClosure
  let M₁ : Submodule ℂ L2 := S₁.topologicalClosure
  have hS₁_le : S₁ ≤ S₀ := Submodule.span_mono (by
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩)
  have hM₁_le : M₁ ≤ M := Submodule.topologicalClosure_mono hS₁_le
  have hM₁_closed : IsClosed (M₁ : Set L2) := S₁.isClosed_topologicalClosure
  have : CompleteSpace M₁ := hM₁_closed.completeSpace_coe
  have hgen0_M : gen 0 ∈ M := S₀.le_topologicalClosure (Submodule.subset_span ⟨0, rfl⟩)
  have h_ortho_M : ∀ (m : ℤ), m < 0 → ∀ v ∈ M, ⟪fourierLp (T := (1 : ℝ)) 2 m, v⟫_ℂ = 0 := by
    intro m hm v hv
    have hspan : ∀ x ∈ S₀, ⟪fourierLp (T := (1 : ℝ)) 2 m, x⟫_ℂ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨n, rfl⟩
        dsimp only [gen]
        rw [inner_L2_fourierLp, fourierCoeff_congr_ae (shiftLI_coe_ae (n : ℤ) (hh₀_mem.toLp h₀))]
        have hcoe : (fun t : C1 => fourier (T := (1 : ℝ)) (n : ℤ) t * (hh₀_mem.toLp h₀ : C1 → ℂ) t) =ᵐ[μ]
            fun t => fourier (T := (1 : ℝ)) (n : ℤ) t * h₀ t := by
          filter_upwards [hh₀_mem.coeFn_toLp] with t ht
          rw [ht]
        rw [fourierCoeff_congr_ae hcoe, fourierCoeff_fourier_mul]
        exact hh₀.2 _ (by omega)
      | zero => simp
      | add x y _ _ hx hy => simp [inner_add_right, hx, hy]
      | smul c x _ hx => simp [inner_smul_right, hx]
    have hcont : Continuous fun x : L2 => ⟪fourierLp (T := (1 : ℝ)) 2 m, x⟫_ℂ :=
      continuous_const.inner continuous_id
    exact (isClosed_singleton (x := (0 : ℂ))).preimage hcont |>.closure_subset_iff.mpr hspan hv
  have h_ortho_M₁ : ∀ v ∈ M₁, ⟪fourierLp (T := (1 : ℝ)) 2 0, v⟫_ℂ = 0 := by
    intro v hv
    have hspan : ∀ x ∈ S₁, ⟪fourierLp (T := (1 : ℝ)) 2 0, x⟫_ℂ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨n, rfl⟩
        dsimp only [gen]
        rw [inner_L2_fourierLp, fourierCoeff_congr_ae (shiftLI_coe_ae ((n + 1 : ℕ) : ℤ) (hh₀_mem.toLp h₀))]
        have hcoe : (fun t : C1 => fourier (T := (1 : ℝ)) ((n + 1 : ℕ) : ℤ) t * (hh₀_mem.toLp h₀ : C1 → ℂ) t) =ᵐ[μ]
            fun t => fourier (T := (1 : ℝ)) ((n + 1 : ℕ) : ℤ) t * h₀ t := by
          filter_upwards [hh₀_mem.coeFn_toLp] with t ht
          rw [ht]
        rw [fourierCoeff_congr_ae hcoe, fourierCoeff_fourier_mul]
        exact hh₀.2 _ (by omega)
      | zero => simp
      | add x y _ _ hx hy => simp [inner_add_right, hx, hy]
      | smul c x _ hx => simp [inner_smul_right, hx]
    have hcont : Continuous fun x : L2 => ⟪fourierLp (T := (1 : ℝ)) 2 0, x⟫_ℂ :=
      continuous_const.inner continuous_id
    exact (isClosed_singleton (x := (0 : ℂ))).preimage hcont |>.closure_subset_iff.mpr hspan hv
  have hgen0_inner : ⟪fourierLp (T := (1 : ℝ)) 2 0, gen 0⟫_ℂ = fourierCoeff h₀ 0 := by
    dsimp only [gen]
    rw [inner_L2_fourierLp, fourierCoeff_congr_ae (shiftLI_coe_ae ((0 : ℕ) : ℤ) (hh₀_mem.toLp h₀))]
    exact congrFun (fourierCoeff_congr_ae (by
      filter_upwards [hh₀_mem.coeFn_toLp] with t ht
      simp [ht])) 0
  have hgen0_not_M₁ : gen 0 ∉ M₁ := by
    intro hmem
    exact hh₀_zero (hgen0_inner ▸ h_ortho_M₁ (gen 0) hmem)
  let w : L2 := gen 0 - M₁.starProjection (gen 0)
  have hw_ne : w ≠ 0 := by
    intro hw0
    have heq : gen 0 = M₁.starProjection (gen 0) := sub_eq_zero.mp hw0
    exact hgen0_not_M₁ (heq ▸ M₁.starProjection_apply_mem (gen 0))
  have hw_M : w ∈ M := Submodule.sub_mem M hgen0_M (hM₁_le (M₁.starProjection_apply_mem (gen 0)))
  have hw_orth : w ∈ M₁ᗮ := M₁.sub_starProjection_mem_orthogonal (gen 0)
  let uLp : L2 := ((‖w‖ : ℂ)⁻¹) • w
  have huLp_norm : ‖uLp‖ = 1 := by
    simp [uLp, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have huLp_M : uLp ∈ M := M.smul_mem _ hw_M
  have huLp_orth : uLp ∈ M₁ᗮ := M₁ᗮ.smul_mem _ hw_orth
  let u : C1 → ℂ := (uLp : C1 → ℂ)
  have hu_H2 : InHardyTwo u := ⟨Lp.memLp uLp, fun m hm => by
    rw [← inner_L2_fourierLp m uLp]
    exact h_ortho_M m hm uLp huLp_M⟩
  have hshift_M_M₁ : ∀ v ∈ M, shiftLI 1 v ∈ M₁ := by
    intro v hv
    have himg : shiftLI 1 '' (S₀ : Set L2) ⊆ (M₁ : Set L2) := by
      rintro _ ⟨x, hx, rfl⟩
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨n, rfl⟩
        have hEq : shiftLI 1 (gen n) = gen (n + 1) := by
          dsimp [gen]
          rw [shiftLI_comp, add_comm]
        rw [hEq]
        exact S₁.le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)
      | zero => rw [map_zero]; exact M₁.zero_mem
      | add x y _ _ hx hy =>
        rw [map_add]
        exact M₁.add_mem hx hy
      | smul c x _ hx =>
        rw [map_smul]
        exact M₁.smul_mem c hx
    have hcl : shiftLI 1 '' closure (S₀ : Set L2) ⊆ closure (shiftLI 1 '' (S₀ : Set L2)) :=
      image_closure_subset_closure_image (shiftLI 1).continuous
    have hvcl : v ∈ closure (S₀ : Set L2) := hv
    change shiftLI 1 v ∈ (M₁ : Set L2)
    rw [← hM₁_closed.closure_eq]
    exact closure_mono himg (hcl ⟨v, hvcl, rfl⟩)
  have hshift_n_M₁ : ∀ n : ℕ, 1 ≤ n → shiftLI (n : ℤ) uLp ∈ M₁ := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => simpa using hshift_M_M₁ uLp huLp_M
    | succ m ih =>
      have h1m : 1 ≤ m + 1 := by omega
      have ih' := ih h1m
      have heq : shiftLI ((m + 1 + 1 : ℕ) : ℤ) uLp = shiftLI 1 (shiftLI ((m + 1 : ℕ) : ℤ) uLp) := by
        rw [shiftLI_comp]
        congr 1; push_cast; ring
      rw [heq]
      exact hshift_M_M₁ _ (hM₁_le ih')
  have h_u_sq_int : Integrable (fun t : C1 => (‖u t‖ ^ 2 : ℂ) - 1) μ := by
    have h1 : Integrable (fun t : C1 => (‖u t‖ ^ 2 : ℂ)) μ := by
      have h0 : Integrable (fun t : C1 => ((‖u t‖ ^ 2 : ℝ) : ℂ)) μ :=
        Complex.ofRealCLM.integrable_comp (Lp.memLp uLp).norm.integrable_sq
      simpa [Complex.ofReal_pow] using h0
    exact h1.sub (integrable_const 1)
  have h_u_sq_pos : ∀ n : ℕ, 1 ≤ n →
      fourierCoeff (fun t : C1 => (‖u t‖ ^ 2 : ℂ)) (n : ℤ) = 0 := by
    intro n hn
    have horth : ⟪shiftLI (n : ℤ) uLp, uLp⟫_ℂ = 0 := by
      have hmem := hshift_n_M₁ n hn
      exact (Submodule.mem_orthogonal M₁ uLp).mp huLp_orth _ hmem
    have heq : ⟪shiftLI (n : ℤ) uLp, uLp⟫_ℂ =
        fourierCoeff (fun t : C1 => (‖u t‖ ^ 2 : ℂ)) (n : ℤ) := by
      rw [L2.inner_def]
      simp only [fourierCoeff, smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [shiftLI_coe_ae (n : ℤ) uLp] with t ht
      rw [ht]
      simp only [RCLike.inner_apply, starRingEnd_apply, star_mul', fourier_neg, u]
      rw [mul_left_comm (uLp t : ℂ), mul_star_self_eq, Complex.ofReal_pow, mul_comm]
    exact heq ▸ horth
  have h_u_sq_coeff : ∀ n : ℤ, fourierCoeff (fun t : C1 => (‖u t‖ ^ 2 : ℂ) - 1) n = 0 := by
    have h_int_sq : Integrable (fun t : C1 => (‖u t‖ ^ 2 : ℂ)) μ := by
      have h0 : Integrable (fun t : C1 => ((‖u t‖ ^ 2 : ℝ) : ℂ)) μ :=
        Complex.ofRealCLM.integrable_comp (Lp.memLp uLp).norm.integrable_sq
      simpa [Complex.ofReal_pow] using h0
    intro n
    rw [fourierCoeff_sub_fun h_int_sq (integrable_const 1) n, fourierCoeff_const]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · have hpos : 1 ≤ (-n).toNat := by omega
      have h1 := h_u_sq_pos (-n).toNat hpos
      have hn_eq : ((-n).toNat : ℤ) = -n := by omega
      rw [hn_eq] at h1
      have hstar : fourierCoeff (fun t : C1 => (‖u t‖ ^ 2 : ℂ)) n =
          star (fourierCoeff (fun t : C1 => (‖u t‖ ^ 2 : ℂ)) (-n)) := by
        conv_lhs =>
          rw [show (fun t : C1 => (‖u t‖ ^ 2 : ℂ)) = fun t => star (‖u t‖ ^ 2 : ℂ) by
            ext t; simp]
        exact fourierCoeff_star (fun t : C1 => (‖u t‖ ^ 2 : ℂ)) n
      rw [hstar, h1, star_zero, if_neg hn.ne, sub_zero]
    · simp only [↓reduceIte]
      have h0 : fourierCoeff (fun t : C1 => (‖u t‖ ^ 2 : ℂ)) 0 = 1 := by
        have hi := eLpNorm_two_sq_eq_integral (Lp.memLp uLp)
        have hu_norm : ∫ t, ‖u t‖ ^ 2 ∂μ = 1 := by
          simpa [u, huLp_norm] using hi
        simp only [fourierCoeff, neg_zero, fourier_zero, smul_eq_mul, one_mul]
        simp_rw [← Complex.ofReal_pow]
        trans ((∫ t, ‖u t‖ ^ 2 ∂μ : ℝ) : ℂ)
        · exact integral_ofReal
        · rw [hu_norm, Complex.ofReal_one]
      rw [h0, sub_self]
    · have hpos : 1 ≤ n.toNat := by omega
      have h1 := h_u_sq_pos n.toNat hpos
      have hn_eq : (n.toNat : ℤ) = n := by omega
      rw [hn_eq] at h1
      rw [h1, if_neg hn.ne', sub_zero]
  have hu_unimod : ∀ᵐ t ∂μ, ‖u t‖ = 1 := by
    have h0 := ae_eq_zero_of_forall_fourierCoeff_eq_zero h_u_sq_int h_u_sq_coeff
    filter_upwards [h0] with t ht
    have hsq : ‖u t‖ ^ 2 - 1 = 0 := by
      have := congr_arg Complex.re ht
      simpa [← Complex.ofReal_pow] using this
    nlinarith [norm_nonneg (u t)]
  have hae_h0 : ∀ᵐ t ∂μ, h₀ t ≠ 0 := by
    have hu_cl : uLp ∈ closure (S₀ : Set L2) := huLp_M
    obtain ⟨seq, hseq_mem, hseq_ten⟩ := exists_seq_tendsto_of_mem_closure hu_cl
    have htm := tendstoInMeasure_of_tendsto_Lp hseq_ten
    obtain ⟨ns, _, hns⟩ := htm.exists_seq_tendsto_ae
    have hseq_zero : ∀ᵐ t ∂μ, ∀ j, h₀ t = 0 → (seq (ns j) : C1 → ℂ) t = 0 := by
      rw [ae_all_iff]
      intro j
      obtain ⟨p, _, hp_ae⟩ := mem_span_shift_exists_poly hh₀_mem (hseq_mem (ns j))
      filter_upwards [hp_ae] with t ht hzero
      rw [ht, hzero, mul_zero]
    filter_upwards [hu_unimod, hns, hseq_zero] with t hut htn hsz hzero
    have ht_lim : Tendsto (fun j => (seq (ns j) : C1 → ℂ) t) atTop (nhds (u t)) := htn
    have ht_zero : (fun j => (seq (ns j) : C1 → ℂ) t) = fun _ => 0 := funext fun j => hsz j hzero
    have hu0 : u t = 0 := tendsto_nhds_unique ht_lim (ht_zero ▸ tendsto_const_nhds)
    rw [hu0, norm_zero] at hut
    norm_num at hut
  have hae_h : ∀ᵐ t ∂μ, h t ≠ 0 := by
    filter_upwards [hae_h0] with t ht hh0t
    apply ht
    simp [h₀, hh0t]
  refine ⟨hae_h, fun hnoinner => ?_⟩
  let a : C1 → ℂ := fun t => star (u t) * h₀ t
  have ha_mem : MemLp a 2 μ := by
    have hu_inf : MemLp (fun t => star (u t)) ∞ μ :=
      memLp_top_of_bound (memLp_star_iff.mpr (Lp.memLp uLp)).aestronglyMeasurable 1
        (by filter_upwards [hu_unimod] with t ht; simp [ht])
    exact memLp_two_mul_of_memLp_infty hu_inf hh₀_mem
  have ha_H2 : InHardyTwo a := by
    refine ⟨ha_mem, fun m hm => ?_⟩
    let n : ℕ := (-m).toNat
    have hn_pos : 1 ≤ n := by omega
    have hgen_n : gen n ∈ M₁ := S₁.le_topologicalClosure (Submodule.subset_span ⟨n - 1, by
      dsimp [gen]; congr 2; omega⟩)
    have horth : ⟪uLp, gen n⟫_ℂ = 0 := by
      have := (Submodule.mem_orthogonal M₁ uLp).mp huLp_orth (gen n) hgen_n
      exact inner_eq_zero_symm.mp this
    have heq : ⟪uLp, gen n⟫_ℂ = fourierCoeff a m := by
      rw [L2.inner_def]
      simp only [fourierCoeff, smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [shiftLI_coe_ae (n : ℤ) (hh₀_mem.toLp h₀), hh₀_mem.coeFn_toLp] with t ht1 ht2
      dsimp only [gen]
      rw [ht1, ht2]
      simp only [RCLike.inner_apply, starRingEnd_apply, a, u]
      have hn_eq : (n : ℤ) = -m := by omega
      rw [hn_eq]
      ring
    rw [← heq, horth]
  let U : C1 → ℂ := fun t => fourier (T := (1 : ℝ)) (k : ℤ) t * u t
  have hU_H2 : InHardyTwo U := by
    refine ⟨memLp_fourier_mul (Lp.memLp uLp) (k : ℤ), fun m hm => ?_⟩
    rw [fourierCoeff_fourier_mul]
    exact hu_H2.2 _ (by omega)
  have hU_unimod : ∀ᵐ t ∂μ, ‖U t‖ = 1 := by
    filter_upwards [hu_unimod] with t ht
    dsimp only [U]
    rw [norm_mul, norm_fourier_eq_one, one_mul, ht]
  have hh_fact : ∀ᵐ t ∂μ, h t = U t * a t := by
    filter_upwards [hu_unimod] with t ht
    have huu : star (u t) * u t = 1 := by
      rw [star_mul_self_eq, ht, one_pow, Complex.ofReal_one]
    simp only [U, a, h₀]
    calc h t
        = (fourier (T := (1 : ℝ)) (k : ℤ) t * fourier (T := (1 : ℝ)) (-k : ℤ) t) * (1 * h t) := by
          rw [← fourier_add, add_neg_cancel, fourier_zero, one_mul, one_mul]
      _ = (fourier (T := (1 : ℝ)) (k : ℤ) t * fourier (T := (1 : ℝ)) (-k : ℤ) t) * ((star (u t) * u t) * h t) := by
          rw [huu]
      _ = (fourier (T := (1 : ℝ)) (k : ℤ) t * u t) * (star (u t) * (fourier (T := (1 : ℝ)) (-k : ℤ) t * h t)) := by
          ring
  have hU_const : ∃ c : ℂ, ∀ᵐ t ∂μ, U t = c := by
    by_contra hnc
    exact hnoinner ⟨U, a, hU_H2, hU_unimod, hnc, ha_H2, hh_fact⟩
  rcases hU_const with ⟨c, hc⟩
  have hc_norm : ‖c‖ = 1 := by
    have h_ex : ∃ t, ‖U t‖ = 1 ∧ U t = c := (hU_unimod.and hc).exists
    rcases h_ex with ⟨t, h1, h2⟩
    rwa [← h2]
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; norm_num)
  have hu_eq : ∀ᵐ t ∂μ, u t = c * fourier (T := (1 : ℝ)) (-k : ℤ) t := by
    filter_upwards [hc] with t ht
    have hUt : (fourier (T := (1 : ℝ)) (k : ℤ) t : ℂ) * u t = c := ht
    calc
      u t = fourier (T := (1 : ℝ)) (-k : ℤ) t * (fourier (T := (1 : ℝ)) (k : ℤ) t * u t) := by
        rw [← mul_assoc, ← fourier_add, neg_add_cancel, fourier_zero, one_mul]
      _ = fourier (T := (1 : ℝ)) (-k : ℤ) t * c := by rw [hUt]
      _ = c * fourier (T := (1 : ℝ)) (-k : ℤ) t := mul_comm _ _
  have hk0 : k = 0 := by
    by_contra hk_ne0
    have hneg : (-k : ℤ) < 0 := by omega
    have h0 : fourierCoeff u (-k : ℤ) = 0 := hu_H2.2 _ hneg
    have h1 : fourierCoeff u (-k : ℤ) = c := by
      rw [fourierCoeff_congr_ae hu_eq, fourierCoeff_const_mul, fourierCoeff_fourier,
        Pi.single_eq_same, mul_one]
    exact hc_ne (h1.symm.trans h0)
  have hk0' : (-k : ℤ) = 0 := by simp [hk0]
  have hh₀_eq_h : h₀ = h := by
    ext t
    simp [h₀, hk0']
  have hM_eq : M = (Submodule.span ℂ (Set.range (fun n : ℕ => shiftLI (n : ℤ) (hh.1.toLp h)))).topologicalClosure := by
    have htoLp : hh₀_mem.toLp h₀ = hh.1.toLp h := Lp.ext <| by
      filter_upwards [hh₀_mem.coeFn_toLp, hh.1.coeFn_toLp] with t ht1 ht2
      rw [ht1, hh₀_eq_h, ht2]
    dsimp [M, S₀, gen]
    rw [htoLp]
  have huLp_eq : uLp = c • fourierLp (T := (1 : ℝ)) 2 0 := Lp.ext <| by
    filter_upwards [hu_eq, coeFn_fourierLp (T := (1 : ℝ)) 2 0,
      Lp.coeFn_smul c (fourierLp (T := (1 : ℝ)) 2 0)] with t ht1 ht2 ht3
    rw [ht3, Pi.smul_apply, smul_eq_mul, ht2, fourier_zero]
    change u t = c * 1
    rw [ht1, hk0', fourier_zero]
  have hf0_M : fourierLp (T := (1 : ℝ)) 2 0 ∈ M := by
    have : fourierLp (T := (1 : ℝ)) 2 0 = c⁻¹ • uLp := by
      rw [huLp_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    rw [this]
    exact M.smul_mem _ huLp_M
  rwa [← hM_eq]

private lemma exists_seq_analyticPoly_tendsto_one {h : C1 → ℂ} (hh : InHardyTwo h)
    (hmem : fourierLp (T := (1 : ℝ)) 2 0 ∈
      (Submodule.span ℂ (Set.range (fun n : ℕ => shiftLI (n : ℤ) (hh.1.toLp h)))).topologicalClosure) :
    ∃ (p : ℕ → C1 → ℂ) (hp : ∀ j, AnalyticPoly (p j)),
      Tendsto (fun j => ((memLp_two_mul_of_memLp_infty (hp j).memLp_infty hh.1).toLp
        (fun t => p j t * h t))) atTop (nhds (fourierLp (T := (1 : ℝ)) 2 0)) := by
  have hcl : fourierLp (T := (1 : ℝ)) 2 0 ∈
      closure (Submodule.span ℂ (Set.range (fun n : ℕ => shiftLI (n : ℤ) (hh.1.toLp h))) : Set L2) := hmem
  obtain ⟨seq, hseq_mem, hseq_ten⟩ := exists_seq_tendsto_of_mem_closure hcl
  choose p hp_poly hp_ae using fun j => mem_span_shift_exists_poly hh.1 (hseq_mem j)
  refine ⟨p, hp_poly, ?_⟩
  refine hseq_ten.congr fun j => Lp.ext ?_
  filter_upwards [hp_ae j,
    (memLp_two_mul_of_memLp_infty (hp_poly j).memLp_infty hh.1).coeFn_toLp] with t ht1 ht2
  rw [ht1, ht2]

private lemma exists_unit_mul_re_eq_zero (I : ℂ) :
    ∃ lam : ℂ, ‖lam‖ = 1 ∧ (lam * I).re = 0 := by
  by_cases hI : I = 0
  · refine ⟨1, by simp, by simp [hI]⟩
  · refine ⟨Complex.I * (star I / (‖I‖ : ℂ)), ?_, ?_⟩
    · simp [div_self (norm_ne_zero_iff.mpr hI)]
    · have hprod : Complex.I * (star I / (‖I‖ : ℂ)) * I = Complex.I * (‖I‖ : ℂ) := by
        rw [mul_assoc, div_mul_eq_mul_div, star_mul_self_eq, sq,
          Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hI))]
      rw [hprod]
      simp

private lemma const_of_inHardyTwo_re_eq_zero {u : C1 → ℂ} (hu : InHardyTwo u)
    (hre : ∀ᵐ t ∂μ, (u t).re = 0) :
    ∃ c : ℂ, ∀ᵐ t ∂μ, u t = c := by
  have hstar_ae : (fun t => star (u t)) =ᵐ[μ] (fun t => -u t) := by
    filter_upwards [hre] with t ht
    apply Complex.ext
    · simp [ht]
    · simp
  have hcoeff : ∀ n : ℤ, fourierCoeff (fun t => u t - fourierCoeff u 0) n = 0 := by
    intro n
    have hint_u : Integrable u μ := hu.1.integrable one_le_two
    rw [fourierCoeff_sub_fun hint_u (integrable_const _) n, fourierCoeff_const]
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hu.2 n hn, if_neg hn.ne, sub_zero]
    · simp
    · have hpos : fourierCoeff u n = 0 := by
        have h1 : fourierCoeff u n = -fourierCoeff (fun t => star (u t)) n := by
          rw [fourierCoeff_congr_ae hstar_ae]
          simp [fourierCoeff, smul_eq_mul, integral_neg]
        rw [h1, fourierCoeff_star, hu.2 (-n) (by omega), star_zero, neg_zero]
      rw [hpos, if_neg hn.ne', sub_zero]
  have h0 := ae_eq_zero_of_forall_fourierCoeff_eq_zero
    ((hu.1.integrable one_le_two).sub (integrable_const _)) hcoeff
  refine ⟨fourierCoeff u 0, ?_⟩
  filter_upwards [h0] with t ht
  exact sub_eq_zero.mp ht

private lemma norm_one_add_sq (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 + z‖ ^ 2 = 2 * (1 + z.re) := by
  have hzz : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  linarith

private lemma norm_one_sub_sq (z : ℂ) (hz : ‖z‖ = 1) :
    ‖1 - z‖ ^ 2 = 2 * (1 - z.re) := by
  have h : ‖1 + (-z)‖ ^ 2 = 2 * (1 + (-z).re) := norm_one_add_sq (-z) (by simpa using hz)
  simpa [sub_eq_add_neg] using h

private lemma decomp_check_norms {f u' f₁ f₂ : C1 → ℂ} (hf_mem : MemLp f 2 μ)
    (hf_norm : eLpNorm f 2 μ = 1) (hf_nz : ∀ᵐ t ∂μ, f t ≠ 0)
    (hu'_H2 : InHardyTwo u') (hu'_unimod : ∀ᵐ t ∂μ, ‖u' t‖ = 1)
    (hu'_nc : ¬ ∃ c : ℂ, ∀ᵐ t ∂μ, u' t = c)
    (hu'_int : (∫ t, (‖f t‖ ^ 2 : ℂ) * u' t ∂μ).re = 0)
    (hf₁_mem : MemLp f₁ 2 μ) (hf₂_mem : MemLp f₂ 2 μ)
    (hf₁_sq : ∀ᵐ t ∂μ, ‖f₁ t‖ ^ 2 = (1 + (u' t).re) * ‖f t‖ ^ 2)
    (hf₂_sq : ∀ᵐ t ∂μ, ‖f₂ t‖ ^ 2 = (1 - (u' t).re) * ‖f t‖ ^ 2) :
    eLpNorm f₁ 2 μ = 1 ∧ eLpNorm f₂ 2 μ = 1 ∧
      (∀ᵐ t ∂μ, ‖f t‖ ^ 2 = (‖f₁ t‖ ^ 2 + ‖f₂ t‖ ^ 2) / 2) ∧
      ¬ (∀ᵐ t ∂μ, ‖f₁ t‖ = ‖f₂ t‖) := by
  have hf_int1 : ∫ t, ‖f t‖ ^ 2 ∂μ = 1 := (eLpNorm_two_eq_one_iff hf_mem).mp hf_norm
  have hf_sq_int : Integrable (fun t => ‖f t‖ ^ 2) μ := hf_mem.norm.integrable_sq
  have hprod_int : Integrable (fun t => (‖f t‖ ^ 2 : ℂ) * u' t) μ := by
    have hu'_inf : MemLp u' ∞ μ :=
      memLp_top_of_bound hu'_H2.1.aestronglyMeasurable 1 (by filter_upwards [hu'_unimod] with t ht; simp [ht])
    have heq : (fun t => (‖f t‖ ^ 2 : ℂ) * u' t) = fun t => u' t * ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
      ext t; simp [Complex.ofReal_pow, mul_comm]
    rw [heq]
    exact (Complex.ofRealCLM.integrable_comp hf_sq_int).bdd_mul (c := 1) hu'_inf.aestronglyMeasurable
      (by filter_upwards [hu'_unimod] with t ht; simp [ht])
  have h_re_int : ∫ t, (u' t).re * ‖f t‖ ^ 2 ∂μ = 0 := by
    have hre1 : (∫ t, (‖f t‖ ^ 2 : ℂ) * u' t ∂μ).re = ∫ t, ((‖f t‖ ^ 2 : ℂ) * u' t).re ∂μ :=
      (integral_re hprod_int).symm
    have hre2 : ∫ t, ((‖f t‖ ^ 2 : ℂ) * u' t).re ∂μ = ∫ t, (u' t).re * ‖f t‖ ^ 2 ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp [← Complex.ofReal_pow, mul_comm]
    rw [← hre2, ← hre1, hu'_int]
  have h_prod_real_int : Integrable (fun t => (u' t).re * ‖f t‖ ^ 2) μ := by
    have heq : (fun t => (u' t).re * ‖f t‖ ^ 2) = fun t => ((‖f t‖ ^ 2 : ℂ) * u' t).re := by
      ext t; simp [← Complex.ofReal_pow, mul_comm]
    rw [heq]
    exact hprod_int.re
  have hf₁_norm : eLpNorm f₁ 2 μ = 1 := by
    rw [eLpNorm_two_eq_one_iff hf₁_mem]
    have h1 := integral_congr_ae hf₁_sq
    rw [h1]
    have hadd : (fun t => (1 + (u' t).re) * ‖f t‖ ^ 2) = fun t => ‖f t‖ ^ 2 + (u' t).re * ‖f t‖ ^ 2 := by
      ext t; ring
    rw [hadd, integral_add hf_sq_int h_prod_real_int, hf_int1, h_re_int, add_zero]
  have hf₂_norm : eLpNorm f₂ 2 μ = 1 := by
    rw [eLpNorm_two_eq_one_iff hf₂_mem]
    have h2 := integral_congr_ae hf₂_sq
    rw [h2]
    have hsub : (fun t => (1 - (u' t).re) * ‖f t‖ ^ 2) = fun t => ‖f t‖ ^ 2 - (u' t).re * ‖f t‖ ^ 2 := by
      ext t; ring
    rw [hsub, integral_sub hf_sq_int h_prod_real_int, hf_int1, h_re_int, sub_zero]
  have havg : ∀ᵐ t ∂μ, ‖f t‖ ^ 2 = (‖f₁ t‖ ^ 2 + ‖f₂ t‖ ^ 2) / 2 := by
    filter_upwards [hf₁_sq, hf₂_sq] with t ht1 ht2
    rw [ht1, ht2]
    ring
  have hneq : ¬ (∀ᵐ t ∂μ, ‖f₁ t‖ = ‖f₂ t‖) := by
    intro heq
    have hre0 : ∀ᵐ t ∂μ, (u' t).re = 0 := by
      filter_upwards [heq, hf₁_sq, hf₂_sq, hf_nz] with t hte h1 h2 hfnz
      have hsq : ‖f₁ t‖ ^ 2 = ‖f₂ t‖ ^ 2 := by rw [hte]
      rw [h1, h2] at hsq
      have hfn2 : ‖f t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hfnz)
      have h11 : 1 + (u' t).re = 1 - (u' t).re := mul_right_cancel₀ hfn2 hsq
      linarith
    exact hu'_nc (const_of_inHardyTwo_re_eq_zero hu'_H2 hre0)
  exact ⟨hf₁_norm, hf₂_norm, havg, hneq⟩

private lemma integral_norm_mul_norm_le (X Y : L2) :
    ∫ t, ‖(X : C1 → ℂ) t‖ * ‖(Y : C1 → ℂ) t‖ ∂μ ≤ ‖X‖ * ‖Y‖ := by
  have hX : MemLp (fun t => (‖(X : C1 → ℂ) t‖ : ℂ)) 2 μ := (Lp.memLp X).norm.ofReal
  have hY : MemLp (fun t => (‖(Y : C1 → ℂ) t‖ : ℂ)) 2 μ := (Lp.memLp Y).norm.ofReal
  let XL : L2 := hX.toLp (fun t => (‖(X : C1 → ℂ) t‖ : ℂ))
  let YL : L2 := hY.toLp (fun t => (‖(Y : C1 → ℂ) t‖ : ℂ))
  have hXL : ‖XL‖ = ‖X‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine le_antisymm (eLpNorm_mono_ae (ae_of_all _ fun t => by simp))
      (eLpNorm_mono_ae (ae_of_all _ fun t => by simp))
  have hYL : ‖YL‖ = ‖Y‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    refine le_antisymm (eLpNorm_mono_ae (ae_of_all _ fun t => by simp))
      (eLpNorm_mono_ae (ae_of_all _ fun t => by simp))
  have hcs : ‖⟪XL, YL⟫_ℂ‖ ≤ ‖X‖ * ‖Y‖ := by
    rw [← hXL, ← hYL]
    exact norm_inner_le_norm XL YL
  have hint_eq : ⟪XL, YL⟫_ℂ = ((∫ t, ‖(X : C1 → ℂ) t‖ * ‖(Y : C1 → ℂ) t‖ ∂μ : ℝ) : ℂ) := by
    rw [L2.inner_def]
    trans (∫ t, ((‖(X : C1 → ℂ) t‖ * ‖(Y : C1 → ℂ) t‖ : ℝ) : ℂ) ∂μ)
    · refine integral_congr_ae ?_
      filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2]
      simp [RCLike.inner_apply, ← Complex.ofReal_mul, mul_comm]
    · exact integral_ofReal
  rw [hint_eq, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg fun t => mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hcs
  exact hcs

private lemma exists_decomp_of_inner_f
    {φ f : C1 → ℂ} (hf : InToeplitzKernel φ f)
    (hf_norm : eLpNorm f 2 μ = 1) (hf_nz : ∀ᵐ t ∂μ, f t ≠ 0)
    (hinner : HasNonconstantInnerFactor f) :
    ∃ f₁ f₂ : C1 → ℂ,
      InToeplitzKernel φ f₁ ∧ InToeplitzKernel φ f₂ ∧
      eLpNorm f₁ 2 μ = 1 ∧ eLpNorm f₂ 2 μ = 1 ∧
      (∀ᵐ t ∂μ, ‖f t‖ ^ 2 = (‖f₁ t‖ ^ 2 + ‖f₂ t‖ ^ 2) / 2) ∧
      ¬ (∀ᵐ t ∂μ, ‖f₁ t‖ = ‖f₂ t‖) := by
  rcases hinner with ⟨u, a, hu_H2, hu_unimod, hu_nc, ha_H2, hfact⟩
  let I : ℂ := ∫ t, (‖f t‖ ^ 2 : ℂ) * u t ∂μ
  obtain ⟨lam, hlam_norm, hlam_re⟩ := exists_unit_mul_re_eq_zero I
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam_norm]; norm_num)
  let u' : C1 → ℂ := fun t => lam * u t
  let a' : C1 → ℂ := fun t => lam⁻¹ * a t
  have hu'_H2 : InHardyTwo u' := inHardyTwo_const_mul lam hu_H2
  have ha'_H2 : InHardyTwo a' := inHardyTwo_const_mul lam⁻¹ ha_H2
  have hu'_unimod : ∀ᵐ t ∂μ, ‖u' t‖ = 1 := by
    filter_upwards [hu_unimod] with t ht
    simp [u', hlam_norm, ht]
  have hu'_inf : MemLp u' ∞ μ :=
    memLp_top_of_bound hu'_H2.1.aestronglyMeasurable 1
      (by filter_upwards [hu'_unimod] with t ht; simp [ht])
  have hu'_nc : ¬ ∃ c : ℂ, ∀ᵐ t ∂μ, u' t = c := by
    rintro ⟨c, hc⟩
    refine hu_nc ⟨lam⁻¹ * c, ?_⟩
    filter_upwards [hc] with t ht
    have h1 : lam * u t = c := ht
    calc u t = lam⁻¹ * (lam * u t) := by rw [← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
      _ = lam⁻¹ * c := by rw [h1]
  have hfact' : ∀ᵐ t ∂μ, f t = u' t * a' t := by
    filter_upwards [hfact] with t ht
    calc f t = u t * a t := ht
      _ = (lam * u t) * (lam⁻¹ * a t) := by
        rw [mul_assoc, mul_left_comm (u t), ← mul_assoc lam lam⁻¹, mul_inv_cancel₀ hlam_ne, one_mul]
  have hu'_int : (∫ t, (‖f t‖ ^ 2 : ℂ) * u' t ∂μ).re = 0 := by
    have heq : ∫ t, (‖f t‖ ^ 2 : ℂ) * u' t ∂μ = lam * I := by
      simp_rw [u', mul_left_comm _ lam, integral_const_mul]
      rfl
    rw [heq, hlam_re]
  let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let f₁ : C1 → ℂ := fun t => r2 * (a' t + f t)
  let f₂ : C1 → ℂ := fun t => r2 * (a' t - f t)
  have hf₁_H2 : InHardyTwo f₁ := inHardyTwo_const_mul r2 (inHardyTwo_add ha'_H2 hf.1)
  have hf₂_H2 : InHardyTwo f₂ := inHardyTwo_const_mul r2 (inHardyTwo_sub ha'_H2 hf.1)
  have hca'_ae : companion φ a' =ᵐ[μ] fun t => u' t * companion φ f t := by
    filter_upwards [hfact', hu'_unimod] with t ht hun
    have huu : u' t * star (u' t) = 1 := by
      rw [mul_star_self_eq, hun, one_pow, Complex.ofReal_one]
    simp only [companion, ht, star_mul']
    calc star (fourier (T := (1 : ℝ)) 1 t) * star (φ t) * star (a' t)
        = (u' t * star (u' t)) * (star (fourier (T := (1 : ℝ)) 1 t) * star (φ t) * star (a' t)) := by
          rw [huu, one_mul]
      _ = u' t * (star (fourier (T := (1 : ℝ)) 1 t) * star (φ t) * (star (u' t) * star (a' t))) := by
          ring
  have hca'_H2 : InHardyTwo (companion φ a') :=
    inHardyTwo_congr_ae (inHardyTwo_mul_of_memLp_infty hu'_H2 hu'_inf hf.2) hca'_ae.symm
  have hcf₁_ae : companion φ f₁ =ᵐ[μ] fun t => r2 * (companion φ a' t + companion φ f t) := by
    filter_upwards with t
    have hr2 : star r2 = r2 := by simp [r2]
    simp only [companion, f₁, mul_add, star_add, star_mul', hr2]
    ring
  have hcf₂_ae : companion φ f₂ =ᵐ[μ] fun t => r2 * (companion φ a' t - companion φ f t) := by
    filter_upwards with t
    have hr2 : star r2 = r2 := by simp [r2]
    simp only [companion, f₂, mul_sub, star_sub, star_mul', hr2]
    ring
  have hf₁_ker : InToeplitzKernel φ f₁ :=
    ⟨hf₁_H2, inHardyTwo_congr_ae (inHardyTwo_const_mul r2 (inHardyTwo_add hca'_H2 hf.2)) hcf₁_ae.symm⟩
  have hf₂_ker : InToeplitzKernel φ f₂ :=
    ⟨hf₂_H2, inHardyTwo_congr_ae (inHardyTwo_const_mul r2 (inHardyTwo_sub hca'_H2 hf.2)) hcf₂_ae.symm⟩
  have hf₁_sq : ∀ᵐ t ∂μ, ‖f₁ t‖ ^ 2 = (1 + (u' t).re) * ‖f t‖ ^ 2 := by
    filter_upwards [hfact', hu'_unimod] with t ht hun
    have hna : ‖a' t‖ = ‖f t‖ := by conv_rhs => rw [ht, norm_mul, hun, one_mul]
    have hf1_eq : f₁ t = r2 * (1 + u' t) * a' t := by
      simp only [f₁, ht]; ring
    rw [hf1_eq, norm_mul, norm_mul, mul_pow, mul_pow, hna]
    have hr2_sq : ‖r2‖ ^ 2 = 1 / 2 := by
      simp [r2, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hr2_sq, norm_one_add_sq (u' t) hun]
    ring
  have hf₂_sq : ∀ᵐ t ∂μ, ‖f₂ t‖ ^ 2 = (1 - (u' t).re) * ‖f t‖ ^ 2 := by
    filter_upwards [hfact', hu'_unimod] with t ht hun
    have hna : ‖a' t‖ = ‖f t‖ := by conv_rhs => rw [ht, norm_mul, hun, one_mul]
    have hf2_eq : f₂ t = r2 * (1 - u' t) * a' t := by
      simp only [f₂, ht]; ring
    rw [hf2_eq, norm_mul, norm_mul, mul_pow, mul_pow, hna]
    have hr2_sq : ‖r2‖ ^ 2 = 1 / 2 := by
      simp [r2, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hr2_sq, norm_one_sub_sq (u' t) hun]
    ring
  obtain ⟨hn1, hn2, havg, hneq⟩ := decomp_check_norms hf.1.1 hf_norm hf_nz hu'_H2 hu'_unimod
    hu'_nc hu'_int hf₁_H2.1 hf₂_H2.1 hf₁_sq hf₂_sq
  exact ⟨f₁, f₂, hf₁_ker, hf₂_ker, hn1, hn2, havg, hneq⟩

private lemma exists_decomp_of_inner_comp
    {φ f : C1 → ℂ} (hf : InToeplitzKernel φ f)
    (hf_norm : eLpNorm f 2 μ = 1) (hf_nz : ∀ᵐ t ∂μ, f t ≠ 0)
    (hinner : HasNonconstantInnerFactor (companion φ f)) :
    ∃ f₁ f₂ : C1 → ℂ,
      InToeplitzKernel φ f₁ ∧ InToeplitzKernel φ f₂ ∧
      eLpNorm f₁ 2 μ = 1 ∧ eLpNorm f₂ 2 μ = 1 ∧
      (∀ᵐ t ∂μ, ‖f t‖ ^ 2 = (‖f₁ t‖ ^ 2 + ‖f₂ t‖ ^ 2) / 2) ∧
      ¬ (∀ᵐ t ∂μ, ‖f₁ t‖ = ‖f₂ t‖) := by
  rcases hinner with ⟨u, b, hu_H2, hu_unimod, hu_nc, hb_H2, hfact⟩
  let I : ℂ := ∫ t, (‖f t‖ ^ 2 : ℂ) * u t ∂μ
  obtain ⟨lam, hlam_norm, hlam_re⟩ := exists_unit_mul_re_eq_zero I
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp (by rw [hlam_norm]; norm_num)
  let u' : C1 → ℂ := fun t => lam * u t
  let b' : C1 → ℂ := fun t => lam⁻¹ * b t
  have hu'_H2 : InHardyTwo u' := inHardyTwo_const_mul lam hu_H2
  have hb'_H2 : InHardyTwo b' := inHardyTwo_const_mul lam⁻¹ hb_H2
  have hu'_unimod : ∀ᵐ t ∂μ, ‖u' t‖ = 1 := by
    filter_upwards [hu_unimod] with t ht
    simp [u', hlam_norm, ht]
  have hu'_inf : MemLp u' ∞ μ :=
    memLp_top_of_bound hu'_H2.1.aestronglyMeasurable 1
      (by filter_upwards [hu'_unimod] with t ht; simp [ht])
  have hu'_nc : ¬ ∃ c : ℂ, ∀ᵐ t ∂μ, u' t = c := by
    rintro ⟨c, hc⟩
    refine hu_nc ⟨lam⁻¹ * c, ?_⟩
    filter_upwards [hc] with t ht
    have h1 : lam * u t = c := ht
    calc u t = lam⁻¹ * (lam * u t) := by rw [← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]
      _ = lam⁻¹ * c := by rw [h1]
  have hfact' : ∀ᵐ t ∂μ, companion φ f t = u' t * b' t := by
    filter_upwards [hfact] with t ht
    calc companion φ f t = u t * b t := ht
      _ = (lam * u t) * (lam⁻¹ * b t) := by
        rw [mul_assoc, mul_left_comm (u t), ← mul_assoc lam lam⁻¹, mul_inv_cancel₀ hlam_ne, one_mul]
  have hu'_int : (∫ t, (‖f t‖ ^ 2 : ℂ) * u' t ∂μ).re = 0 := by
    have heq : ∫ t, (‖f t‖ ^ 2 : ℂ) * u' t ∂μ = lam * I := by
      simp_rw [u', mul_left_comm _ lam, integral_const_mul]
      rfl
    rw [heq, hlam_re]
  let r2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let f₁ : C1 → ℂ := fun t => r2 * (f t + u' t * f t)
  let f₂ : C1 → ℂ := fun t => r2 * (f t - u' t * f t)
  have hu'f_H2 : InHardyTwo (fun t => u' t * f t) :=
    inHardyTwo_mul_of_memLp_infty hu'_H2 hu'_inf hf.1
  have hf₁_H2 : InHardyTwo f₁ := inHardyTwo_const_mul r2 (inHardyTwo_add hf.1 hu'f_H2)
  have hf₂_H2 : InHardyTwo f₂ := inHardyTwo_const_mul r2 (inHardyTwo_sub hf.1 hu'f_H2)
  have hcf₁_ae : companion φ f₁ =ᵐ[μ] fun t => r2 * (companion φ f t + b' t) := by
    filter_upwards [hfact', hu'_unimod] with t ht hun
    have hsu : star (u' t) * u' t = 1 := by
      rw [star_mul_self_eq, hun, one_pow, Complex.ofReal_one]
    have hr2 : star r2 = r2 := by simp [r2]
    have hcomp_mul : star (u' t) * companion φ f t = b' t := by
      rw [ht, ← mul_assoc, hsu, one_mul]
    simp only [companion, star_mul'] at hcomp_mul
    simp only [companion, f₁, mul_add, star_add, star_mul', hr2]
    rw [← hcomp_mul]
    ring
  have hcf₂_ae : companion φ f₂ =ᵐ[μ] fun t => r2 * (companion φ f t - b' t) := by
    filter_upwards [hfact', hu'_unimod] with t ht hun
    have hsu : star (u' t) * u' t = 1 := by
      rw [star_mul_self_eq, hun, one_pow, Complex.ofReal_one]
    have hr2 : star r2 = r2 := by simp [r2]
    have hcomp_mul : star (u' t) * companion φ f t = b' t := by
      rw [ht, ← mul_assoc, hsu, one_mul]
    simp only [companion, star_mul'] at hcomp_mul
    simp only [companion, f₂, mul_sub, star_sub, star_mul', hr2]
    rw [← hcomp_mul]
    ring
  have hf₁_ker : InToeplitzKernel φ f₁ :=
    ⟨hf₁_H2, inHardyTwo_congr_ae (inHardyTwo_const_mul r2 (inHardyTwo_add hf.2 hb'_H2)) hcf₁_ae.symm⟩
  have hf₂_ker : InToeplitzKernel φ f₂ :=
    ⟨hf₂_H2, inHardyTwo_congr_ae (inHardyTwo_const_mul r2 (inHardyTwo_sub hf.2 hb'_H2)) hcf₂_ae.symm⟩
  have hf₁_sq : ∀ᵐ t ∂μ, ‖f₁ t‖ ^ 2 = (1 + (u' t).re) * ‖f t‖ ^ 2 := by
    filter_upwards [hu'_unimod] with t hun
    have hf1_eq : f₁ t = r2 * (1 + u' t) * f t := by simp only [f₁]; ring
    rw [hf1_eq, norm_mul, norm_mul, mul_pow, mul_pow]
    have hr2_sq : ‖r2‖ ^ 2 = 1 / 2 := by
      simp [r2, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hr2_sq, norm_one_add_sq (u' t) hun]
    ring
  have hf₂_sq : ∀ᵐ t ∂μ, ‖f₂ t‖ ^ 2 = (1 - (u' t).re) * ‖f t‖ ^ 2 := by
    filter_upwards [hu'_unimod] with t hun
    have hf2_eq : f₂ t = r2 * (1 - u' t) * f t := by simp only [f₂]; ring
    rw [hf2_eq, norm_mul, norm_mul, mul_pow, mul_pow]
    have hr2_sq : ‖r2‖ ^ 2 = 1 / 2 := by
      simp [r2, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hr2_sq, norm_one_sub_sq (u' t) hun]
    ring
  obtain ⟨hn1, hn2, havg, hneq⟩ := decomp_check_norms hf.1.1 hf_norm hf_nz hu'_H2 hu'_unimod
    hu'_nc hu'_int hf₁_H2.1 hf₂_H2.1 hf₁_sq hf₂_sq
  exact ⟨f₁, f₂, hf₁_ker, hf₂_ker, hn1, hn2, havg, hneq⟩

private lemma aesm_norm_sq_ratio_ofReal {a b : C1 → ℂ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ) :
    AEStronglyMeasurable (fun t => (((‖a t‖ ^ 2 - ‖b t‖ ^ 2) / ‖b t‖ ^ 2 : ℝ) : ℂ)) μ :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable
    (((ha.aemeasurable.norm.pow_const 2).sub (hb.aemeasurable.norm.pow_const 2)).div
      (hb.aemeasurable.norm.pow_const 2)).aestronglyMeasurable

private lemma main_proof : type_of% @OMA.S_arxiv_1812_06586.main := by
  intro φ f hφ hφ_nz hf_ker hf_norm
  have hf_nzae : ¬ ∀ᵐ t ∂μ, f t = 0 := by
    intro h0
    have hnorm0 : eLpNorm f 2 μ = 0 :=
      (eLpNorm_eq_zero_iff hf_ker.1.1.aestronglyMeasurable (by norm_num)).mpr h0
    rw [hnorm0] at hf_norm
    exact zero_ne_one hf_norm
  obtain ⟨hf_nz, hf_dense⟩ := beurling_projection hf_ker.1 hf_nzae
  constructor
  · rintro ⟨f₁, f₂, hf₁_ker, hf₂_ker, hf₁_norm, hf₂_norm, havg, hneq⟩
    by_contra hno
    push Not at hno
    rcases hno with ⟨hno_f, hno_cf⟩
    have hcf_nzae : ¬ ∀ᵐ t ∂μ, companion φ f t = 0 := by
      intro hcf0
      apply hφ_nz
      filter_upwards [hcf0, hf_nz] with t hct hft
      simp only [companion, star_eq_zero] at hct
      have h1 : (fourier (T := (1 : ℝ)) 1 t : ℂ) ≠ 0 := by
        rw [← norm_ne_zero_iff]; exact (norm_fourier_eq_one 1 t).symm ▸ one_ne_zero
      rcases mul_eq_zero.mp hct with h12 | hft0
      · rcases mul_eq_zero.mp h12 with hfour | hphi
        · exact absurd hfour h1
        · exact hphi
      · exact absurd hft0 hft
    obtain ⟨_, hcf_dense⟩ := beurling_projection hf_ker.2 hcf_nzae
    obtain ⟨p, hp_poly, hp_ten⟩ :=
      exists_seq_analyticPoly_tendsto_one hf_ker.1 (hf_dense hno_f)
    obtain ⟨q, hq_poly, hq_ten⟩ :=
      exists_seq_analyticPoly_tendsto_one hf_ker.2 (hcf_dense hno_cf)
    let Ψr : C1 → ℝ := fun t => (‖f₁ t‖ ^ 2 - ‖f t‖ ^ 2) / ‖f t‖ ^ 2
    let Ψ : C1 → ℂ := fun t => (Ψr t : ℂ)
    have hΨr_bdd : ∀ᵐ t ∂μ, |Ψr t| ≤ 1 := by
      filter_upwards [hf_nz, havg] with t hfn havg_t
      have hpos : 0 < ‖f t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hfn)
      have hle2 : ‖f₁ t‖ ^ 2 ≤ 2 * ‖f t‖ ^ 2 := by
        have hnn : 0 ≤ ‖f₂ t‖ ^ 2 := sq_nonneg _
        linarith
      simp only [Ψr, abs_div, abs_of_pos hpos, div_le_one hpos]
      rw [abs_le]
      constructor <;> linarith [sq_nonneg ‖f₁ t‖]
    have hΨ_meas : AEStronglyMeasurable Ψ μ :=
      aesm_norm_sq_ratio_ofReal hf₁_ker.1.1.aestronglyMeasurable hf_ker.1.1.aestronglyMeasurable
    have hΨ_inf : MemLp Ψ ⊤ μ :=
      memLp_top_of_bound hΨ_meas 1 (by filter_upwards [hΨr_bdd] with t ht; simpa [Ψ] using ht)
    have hΨ_int : Integrable Ψ μ :=
      (memLp_two_of_memLp_infty hΨ_inf).integrable one_le_two
    have hΨ_neg : ∀ m : ℤ, m < 0 → fourierCoeff Ψ m = 0 := by
      intro m hm
      have hseq_zero : ∀ j : ℕ,
          fourierCoeff (fun t => Ψ t * (p j t * f t) * (q j t * companion φ f t)) m = 0 := by
        intro j
        have hpf1 : InHardyTwo (fun t => p j t * f₁ t) :=
          inHardyTwo_mul_of_memLp_infty (hp_poly j).inHardyTwo (hp_poly j).memLp_infty hf₁_ker.1
        have hqcf1 : InHardyTwo (fun t => q j t * companion φ f₁ t) :=
          inHardyTwo_mul_of_memLp_infty (hq_poly j).inHardyTwo (hq_poly j).memLp_infty hf₁_ker.2
        have hpf : InHardyTwo (fun t => p j t * f t) :=
          inHardyTwo_mul_of_memLp_infty (hp_poly j).inHardyTwo (hp_poly j).memLp_infty hf_ker.1
        have hqcf : InHardyTwo (fun t => q j t * companion φ f t) :=
          inHardyTwo_mul_of_memLp_infty (hq_poly j).inHardyTwo (hq_poly j).memLp_infty hf_ker.2
        have hae : (fun t => Ψ t * (p j t * f t) * (q j t * companion φ f t)) =ᵐ[μ]
            fun t => (p j t * f₁ t) * (q j t * companion φ f₁ t) -
              (p j t * f t) * (q j t * companion φ f t) := by
          filter_upwards [hf_nz] with t hfn
          have hfn2 : ((‖f t‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfn))
          have h1 : f₁ t * companion φ f₁ t =
              ((‖f₁ t‖ ^ 2 : ℝ) : ℂ) * star (fourier (T := (1 : ℝ)) 1 t * φ t) := by
            simp only [companion, star_mul']
            rw [mul_left_comm (f₁ t), mul_star_self_eq]
            ring
          have h0 : f t * companion φ f t =
              ((‖f t‖ ^ 2 : ℝ) : ℂ) * star (fourier (T := (1 : ℝ)) 1 t * φ t) := by
            simp only [companion, star_mul']
            rw [mul_left_comm (f t), mul_star_self_eq]
            ring
          have hL : (p j t * f₁ t) * (q j t * companion φ f₁ t) -
              (p j t * f t) * (q j t * companion φ f t) =
              (p j t * q j t) * (f₁ t * companion φ f₁ t - f t * companion φ f t) := by ring
          have hR : Ψ t * (p j t * f t) * (q j t * companion φ f t) =
              (p j t * q j t) * (Ψ t * (f t * companion φ f t)) := by ring
          rw [hL, hR, h1, h0]
          simp only [Ψ, Ψr, Complex.ofReal_div, Complex.ofReal_sub]
          field_simp [hfn2]
        rw [fourierCoeff_congr_ae hae]
        rw [fourierCoeff_sub_fun
          (show Integrable (fun t => p j t * f₁ t * (q j t * companion φ f₁ t)) μ from
            hpf1.1.integrable_mul hqcf1.1)
          (show Integrable (fun t => p j t * f t * (q j t * companion φ f t)) μ from
            hpf.1.integrable_mul hqcf.1) m]
        rw [fourierCoeff_mul_eq_zero_of_InHardyTwo hpf1 hqcf1 hm,
          fourierCoeff_mul_eq_zero_of_InHardyTwo hpf hqcf hm, sub_zero]
      have h_int_tend : Tendsto (fun j : ℕ =>
          ∫ t, ‖Ψ t * (p j t * f t) * (q j t * companion φ f t) - Ψ t‖ ∂μ)
          atTop (nhds 0) := by
        let A : ℕ → L2 := fun j =>
          (memLp_two_mul_of_memLp_infty (hp_poly j).memLp_infty hf_ker.1.1).toLp (fun t => p j t * f t)
        let B : ℕ → L2 := fun j =>
          (memLp_two_mul_of_memLp_infty (hq_poly j).memLp_infty hf_ker.2.1).toLp
            (fun t => q j t * companion φ f t)
        let oneL2 : L2 := fourierLp (T := (1 : ℝ)) 2 0
        have hA_norm : Tendsto (fun j => ‖A j - oneL2‖) atTop (nhds 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hp_ten
        have hB_norm : Tendsto (fun j => ‖B j - oneL2‖) atTop (nhds 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hq_ten
        have hB_lim : Tendsto (fun j => ‖B j‖) atTop (nhds ‖oneL2‖) :=
          (continuous_norm.tendsto _).comp hq_ten
        have h_prod_lim : Tendsto (fun j => ‖A j - oneL2‖ * ‖B j‖ + 1 * ‖B j - oneL2‖)
            atTop (nhds (0 * ‖oneL2‖ + 1 * 0)) :=
          (hA_norm.mul hB_lim).add (tendsto_const_nhds.mul hB_norm)
        rw [zero_mul, mul_zero, add_zero] at h_prod_lim
        refine squeeze_zero (fun j => integral_nonneg fun t => norm_nonneg _) (fun j => ?_) h_prod_lim
        have h_int_bnd : ∫ t, ‖Ψ t * (p j t * f t) * (q j t * companion φ f t) - Ψ t‖ ∂μ ≤
            ∫ t, ‖((A j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t)‖ * ‖(B j : C1 → ℂ) t‖ +
              ‖(B j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t‖ ∂μ := by
          have hint_lhs : Integrable
              (fun t => ‖Ψ t * (p j t * f t) * (q j t * companion φ f t) - Ψ t‖) μ := by
            have hmemA := memLp_two_mul_of_memLp_infty (hp_poly j).memLp_infty hf_ker.1.1
            have hmemB := memLp_two_mul_of_memLp_infty (hq_poly j).memLp_infty hf_ker.2.1
            have hmemAB : Integrable (fun t => (p j t * f t) * (q j t * companion φ f t)) μ :=
              hmemA.integrable_mul hmemB
            have hΨAB : Integrable (fun t => Ψ t * (p j t * f t) * (q j t * companion φ f t)) μ := by
              have heq : (fun t => Ψ t * (p j t * f t) * (q j t * companion φ f t)) =
                  fun t => Ψ t * ((p j t * f t) * (q j t * companion φ f t)) := by
                ext t; ring
              rw [heq]
              exact hmemAB.bdd_mul hΨ_meas (by filter_upwards [hΨr_bdd] with t ht; simpa [Ψ] using ht)
            exact (hΨAB.sub hΨ_int).norm
          have hint_rhs : Integrable
              (fun t => ‖((A j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t)‖ * ‖(B j : C1 → ℂ) t‖ +
                ‖(B j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t‖) μ := by
            have h1 : Integrable
                (fun t => ‖(A j - oneL2 : L2) t‖ * ‖(B j : C1 → ℂ) t‖) μ :=
              (Lp.memLp (A j - oneL2)).norm.integrable_mul (Lp.memLp (B j)).norm
            have h1' : Integrable
                (fun t => ‖((A j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t)‖ * ‖(B j : C1 → ℂ) t‖) μ := by
              refine h1.congr ?_
              filter_upwards [Lp.coeFn_sub (A j) oneL2] with t ht
              simp only [ht, Pi.sub_apply]
            have h2 : Integrable
                (fun t => ‖(B j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t‖) μ :=
              ((Lp.memLp (B j - oneL2)).integrable one_le_two).norm.congr (by
                filter_upwards [Lp.coeFn_sub (B j) oneL2] with t ht
                simp only [ht, Pi.sub_apply])
            exact h1'.add h2
          refine integral_mono_ae hint_lhs hint_rhs ?_
          filter_upwards [hΨr_bdd,
            (memLp_two_mul_of_memLp_infty (hp_poly j).memLp_infty hf_ker.1.1).coeFn_toLp,
            (memLp_two_mul_of_memLp_infty (hq_poly j).memLp_infty hf_ker.2.1).coeFn_toLp,
            coeFn_fourierLp (T := (1 : ℝ)) 2 0] with t hΨt hAt hBt h1t
          have h1_eq : (oneL2 : C1 → ℂ) t = 1 := by
            change (fourierLp (T := (1 : ℝ)) 2 0 : C1 → ℂ) t = 1
            rw [h1t]; simp
          have hfact_eq : Ψ t * (p j t * f t) * (q j t * companion φ f t) - Ψ t =
              Ψ t * ((A j t - oneL2 t) * B j t + (B j t - oneL2 t)) := by
            rw [hAt, hBt, h1_eq]; ring
          rw [hfact_eq, norm_mul]
          calc
            ‖Ψ t‖ * ‖(A j t - oneL2 t) * B j t + (B j t - oneL2 t)‖
                ≤ 1 * ‖(A j t - oneL2 t) * B j t + (B j t - oneL2 t)‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              simpa [Ψ] using hΨt
            _ ≤ ‖(A j t - oneL2 t) * B j t‖ + ‖B j t - oneL2 t‖ := by
              rw [one_mul]; exact norm_add_le _ _
            _ = ‖A j t - oneL2 t‖ * ‖B j t‖ + ‖B j t - oneL2 t‖ := by rw [norm_mul]
        refine h_int_bnd.trans ?_
        have h1 : Integrable
            (fun t => ‖(A j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t‖ * ‖(B j : C1 → ℂ) t‖) μ :=
          ((Lp.memLp (A j - oneL2)).norm.integrable_mul (Lp.memLp (B j)).norm).congr (by
            filter_upwards [Lp.coeFn_sub (A j) oneL2] with t ht; simp only [Pi.mul_apply, ht, Pi.sub_apply])
        have h2 : Integrable
            (fun t => ‖(B j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t‖) μ :=
          ((Lp.memLp (B j - oneL2)).integrable one_le_two).norm.congr (by
            filter_upwards [Lp.coeFn_sub (B j) oneL2] with t ht; simp only [ht, Pi.sub_apply])
        rw [integral_add h1 h2]
        have hcs1 : ∫ t, ‖(A j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t‖ * ‖(B j : C1 → ℂ) t‖ ∂μ ≤
            ‖A j - oneL2‖ * ‖B j‖ := by
          have h := integral_norm_mul_norm_le (A j - oneL2) (B j)
          refine (le_of_eq ?_).trans h
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (A j) oneL2] with t ht
          simp only [ht, Pi.sub_apply]
        have hcs2 : ∫ t, ‖(B j : C1 → ℂ) t - (oneL2 : C1 → ℂ) t‖ ∂μ ≤
            1 * ‖B j - oneL2‖ := by
          have h := integral_norm_mul_norm_le (B j - oneL2) oneL2
          have hone_norm : ‖oneL2‖ = 1 :=
            (orthonormal_fourier (T := (1 : ℝ))).norm_eq_one 0
          rw [hone_norm, mul_one] at h
          rw [one_mul]
          refine (le_of_eq ?_).trans h
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (B j) oneL2, coeFn_fourierLp (T := (1 : ℝ)) 2 0] with t ht1 ht2
          have h1n : ‖(oneL2 : C1 → ℂ) t‖ = 1 := by
            change ‖(fourierLp (T := (1 : ℝ)) 2 0 : C1 → ℂ) t‖ = 1
            rw [ht2, norm_fourier_eq_one]
          rw [ht1, Pi.sub_apply, h1n, mul_one]
        exact add_le_add hcs1 hcs2
      have hnorm_le : ∀ j : ℕ, ‖fourierCoeff Ψ m‖ ≤
          ∫ t, ‖Ψ t * (p j t * f t) * (q j t * companion φ f t) - Ψ t‖ ∂μ := by
        intro j
        have hmemA := memLp_two_mul_of_memLp_infty (hp_poly j).memLp_infty hf_ker.1.1
        have hmemB := memLp_two_mul_of_memLp_infty (hq_poly j).memLp_infty hf_ker.2.1
        have hΨAB : Integrable
            (fun t => Ψ t * (p j t * f t) * (q j t * companion φ f t)) μ := by
          have heq : (fun t => Ψ t * (p j t * f t) * (q j t * companion φ f t)) =
              fun t => Ψ t * ((p j t * f t) * (q j t * companion φ f t)) := by
            ext t; ring
          rw [heq]
          exact (hmemA.integrable_mul hmemB).bdd_mul hΨ_meas
            (by filter_upwards [hΨr_bdd] with t ht; simpa [Ψ] using ht)
        have hsub : fourierCoeff (fun t => Ψ t * (p j t * f t) * (q j t * companion φ f t) - Ψ t) m =
            -fourierCoeff Ψ m := by
          rw [fourierCoeff_sub_fun hΨAB hΨ_int m, hseq_zero j, zero_sub]
        have hn := norm_fourierCoeff_le (hΨAB.sub hΨ_int) m
        change ‖fourierCoeff (fun t => Ψ t * (p j t * f t) * (q j t * companion φ f t) - Ψ t) m‖ ≤
          ∫ t, ‖Ψ t * (p j t * f t) * (q j t * companion φ f t) - Ψ t‖ ∂μ at hn
        rw [hsub, norm_neg] at hn
        exact hn
      exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto h_int_tend (Eventually.of_forall hnorm_le)) (norm_nonneg _))
    have hΨ_coeff : ∀ n : ℤ, fourierCoeff (fun t => Ψ t - fourierCoeff Ψ 0) n = 0 := by
      intro n
      rw [fourierCoeff_sub_fun hΨ_int (integrable_const _) n, fourierCoeff_const]
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · rw [hΨ_neg n hn, if_neg hn.ne, sub_zero]
      · simp
      · have hpos : fourierCoeff Ψ n = 0 := by
          have hstar_eq : (fun t => star (Ψ t)) = Ψ := by
            ext t; simp [Ψ]
          have h1 : fourierCoeff Ψ n = star (fourierCoeff Ψ (-n)) := by
            conv_lhs => rw [← hstar_eq]
            exact fourierCoeff_star Ψ n
          rw [h1, hΨ_neg (-n) (by omega), star_zero]
        rw [hpos, if_neg hn.ne', sub_zero]
    have hΨ_const : ∀ᵐ t ∂μ, Ψ t = fourierCoeff Ψ 0 := by
      have h0 := ae_eq_zero_of_forall_fourierCoeff_eq_zero
        (hΨ_int.sub (integrable_const _)) hΨ_coeff
      filter_upwards [h0] with t ht
      exact sub_eq_zero.mp ht
    let c : ℂ := fourierCoeff Ψ 0
    have hc0 : c = 0 := by
      have hint1 : ∫ t, ‖f₁ t‖ ^ 2 ∂μ = 1 :=
        (eLpNorm_two_eq_one_iff hf₁_ker.1.1).mp hf₁_norm
      have hint0 : ∫ t, ‖f t‖ ^ 2 ∂μ = 1 :=
        (eLpNorm_two_eq_one_iff hf_ker.1.1).mp hf_norm
      have hprod_eq : (fun t => Ψ t * ((‖f t‖ ^ 2 : ℝ) : ℂ)) =ᵐ[μ]
          fun t => ((‖f₁ t‖ ^ 2 : ℝ) : ℂ) - ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [hf_nz] with t hfn
        have hfn2 : ((‖f t‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hfn))
        simp only [Ψ, Ψr, Complex.ofReal_div, Complex.ofReal_sub]
        exact div_mul_cancel₀ _ hfn2
      have hlhs : ∫ t, Ψ t * ((‖f t‖ ^ 2 : ℝ) : ℂ) ∂μ = c := by
        have hc_ae : (fun t => Ψ t * ((‖f t‖ ^ 2 : ℝ) : ℂ)) =ᵐ[μ]
            fun t => c * ((‖f t‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [hΨ_const] with t ht; rw [ht]
        have hof : ∫ a : C1, ((‖f a‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ a : C1, ‖f a‖ ^ 2 ∂μ : ℝ) : ℂ) :=
          integral_ofReal
        rw [integral_congr_ae hc_ae, integral_const_mul, hof, hint0,
          Complex.ofReal_one, mul_one]
      have hrhs : ∫ t, (((‖f₁ t‖ ^ 2 : ℝ) : ℂ) - ((‖f t‖ ^ 2 : ℝ) : ℂ)) ∂μ = 0 := by
        have hof1 : ∫ a : C1, ((‖f₁ a‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ a : C1, ‖f₁ a‖ ^ 2 ∂μ : ℝ) : ℂ) :=
          integral_ofReal
        have hof0 : ∫ a : C1, ((‖f a‖ ^ 2 : ℝ) : ℂ) ∂μ = ((∫ a : C1, ‖f a‖ ^ 2 ∂μ : ℝ) : ℂ) :=
          integral_ofReal
        rw [integral_sub
            hf₁_ker.1.1.norm.integrable_sq.ofReal
            hf_ker.1.1.norm.integrable_sq.ofReal,
          hof1, hof0, hint1, hint0, sub_self]
      rw [integral_congr_ae hprod_eq, hrhs] at hlhs
      exact hlhs.symm
    apply hneq
    filter_upwards [hΨ_const, hf_nz, havg] with t ht hfn havg_t
    have hΨ0 : Ψ t = 0 := ht.trans hc0
    have hΨr0 : Ψr t = 0 := by
      have := congr_arg Complex.re hΨ0
      simpa [Ψ] using this
    have hfn2 : ‖f t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hfn)
    have hsq1 : ‖f₁ t‖ ^ 2 = ‖f t‖ ^ 2 := by
      have hdiv := div_eq_zero_iff.mp hΨr0
      rcases hdiv with hsub | h0
      · exact sub_eq_zero.mp hsub
      · exact absurd h0 hfn2
    have hsq2 : ‖f₂ t‖ ^ 2 = ‖f₁ t‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (f₁ t), norm_nonneg (f₂ t)]
  · rintro (hinf | hincf)
    · exact exists_decomp_of_inner_f hf_ker hf_norm hf_nz hinf
    · exact exists_decomp_of_inner_comp hf_ker hf_norm hf_nz hincf

end

end OMA.Arxiv1812

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_06586.main :=
  OMA.Arxiv1812.main_proof
