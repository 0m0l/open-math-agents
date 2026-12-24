import OMAStatements.S_mo_146057
import Mathlib

-- Problem: A question about fractional integrals
-- Upstream: formal-conjectures statements/mo-146057.lean:0 (declaration OMA.S_mo_146057.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11401ee562b9f3f3a9ede93a1fb31b0054ab481e/proofs/mo-218508.R3.H3.lean#L82-L117 (via LTS Wiki)
-- Credit: @para1lel

namespace MO218508H3

noncomputable section

open Set Real MeasureTheory Filter Topology Complex

open scoped FourierTransform ComplexInnerProductSpace NNReal ENNReal

lemma fourier_toLp_ae_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    ((𝓕 (hf2.toLp f) : Lp (α := E) ℂ 2 volume) : E → ℂ) =ᵐ[volume] 𝓕 f := by
  set F : Lp (α := E) ℂ 2 volume := hf2.toLp f
  set G : Lp (α := E) ℂ 2 volume := 𝓕 F
  have hG_loc : LocallyIntegrable (G : E → ℂ) volume :=
    (Lp.memLp G).locallyIntegrable (by norm_num)
  have hFf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf1
  have hFf_loc : LocallyIntegrable (𝓕 f) volume := hFf_cont.locallyIntegrable
  suffices hdiff : ((G : E → ℂ) - 𝓕 f) =ᵐ[volume] 0 by
    filter_upwards [hdiff] with x hx
    exact sub_eq_zero.mp hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG_loc.sub hFf_loc) ?_
  intro g hg_smth hg_cpt
  let ψ : SchwartzMap E ℂ :=
    (hg_cpt.comp_left rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_smth)
  have hψ_apply : ∀ x, ψ x = (g x : ℂ) := fun _ => rfl
  have h1 : ∫ x, g x • (G x : ℂ) = (G : TemperedDistribution E ℂ) ψ := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [hψ_apply, Complex.real_smul]
  have h2 : (G : TemperedDistribution E ℂ) ψ = (F : TemperedDistribution E ℂ) (𝓕 ψ) := by
    rw [← Lp.fourier_toTemperedDistribution_eq F]
    rfl
  have h3 : (F : TemperedDistribution E ℂ) (𝓕 ψ) = ∫ x, (𝓕 (ψ : E → ℂ) x) * f x := by
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
    simp
  have h4 : ∫ x, (𝓕 (ψ : E → ℂ) x) * f x = ∫ x, (ψ x) * (𝓕 f x) := by
    let L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun x y : E => @inner ℝ E _ x y)
        (fun _ _ _ => inner_add_left _ _ _) (fun _ _ _ => inner_smul_left _ _ _)
        (fun _ _ _ => inner_add_right _ _ _) (fun _ _ _ => inner_smul_right _ _ _)
    have hL : Continuous fun p : E × E => L p.1 p.2 := continuous_inner
    have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (e := Real.fourierChar) (μ := (volume : Measure E)) (ν := (volume : Measure E))
      (L := L) Real.continuous_fourierChar hL (ψ.integrable) hf1
    have hsymm : L.flip = L := by
      ext x y; exact real_inner_comm x y
    rw [hsymm] at hflip
    simpa only [Real.fourier_eq, VectorFourier.fourierIntegral, smul_eq_mul, L,
      LinearMap.mk₂_apply] using hflip
  have h5 : ∫ x, (ψ x) * (𝓕 f x) = ∫ x, g x • (𝓕 f x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [hψ_apply, Complex.real_smul]
  have hG_int : Integrable (fun x => g x • (G x : ℂ)) := by
    have hmem : Integrable (fun x => (ψ x) * (G x : ℂ)) := by
      have hψ2 : MemLp (ψ : E → ℂ) 2 volume := ψ.memLp 2 volume
      exact hψ2.integrable_mul (Lp.memLp G)
    simpa [hψ_apply, Complex.real_smul] using hmem
  have hFf_int : Integrable (fun x => g x • (𝓕 f x)) := by
    exact (hg_smth.continuous.smul hFf_cont).integrable_of_hasCompactSupport
      (hg_cpt.smul_right)
  have hsub : (fun x => g x • ((G : E → ℂ) - 𝓕 f) x) =
      (fun x => g x • (G x : ℂ) - g x • (𝓕 f x)) := by
    ext x; simp [smul_sub]
  rw [hsub, integral_sub hG_int hFf_int, h1, h2, h3, h4, h5, sub_self]

lemma plancherel_L1_L2 {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume) :
    MemLp (𝓕 f) 2 volume ∧ Integrable (fun y => ‖𝓕 f y‖ ^ 2) volume ∧
      (∫ y, ‖𝓕 f y‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  have hae := fourier_toLp_ae_eq hf1 hf2
  set F : Lp (α := E) ℂ 2 volume := hf2.toLp f
  set G : Lp (α := E) ℂ 2 volume := 𝓕 F
  have hFf2 : MemLp (𝓕 f) 2 volume := (Lp.memLp G).ae_eq hae
  have hnorm : ‖G‖ = ‖F‖ := Lp.norm_fourier_eq F
  have hsq : ‖G‖ ^ 2 = ‖F‖ ^ 2 := congrArg (· ^ 2) hnorm
  have hGsq : ‖G‖ ^ 2 = ∫ y, ‖(G : E → ℂ) y‖ ^ 2 := by
    have hre := congrArg Complex.re (L2.inner_def G G)
    rw [inner_self_eq_norm_sq_to_K] at hre
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner G G)]
    congr 1; ext y; simp [← Complex.ofReal_pow]
  have hFsq : ‖F‖ ^ 2 = ∫ x, ‖(F : E → ℂ) x‖ ^ 2 := by
    have hre := congrArg Complex.re (L2.inner_def F F)
    rw [inner_self_eq_norm_sq_to_K] at hre
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [hre, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner F F)]
    congr 1; ext x; simp [← Complex.ofReal_pow]
  have hGeq : ∫ y, ‖(G : E → ℂ) y‖ ^ 2 = ∫ y, ‖𝓕 f y‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    simp only [hy]
  have hFeq : ∫ x, ‖(F : E → ℂ) x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with x hx
    change ‖(hf2.toLp f : E → ℂ) x‖ ^ 2 = ‖f x‖ ^ 2
    rw [hx]
  have hint_sq : Integrable (fun y => ‖𝓕 f y‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hFf2.aestronglyMeasurable).mp hFf2
  exact ⟨hFf2, hint_sq, by linarith⟩

end

end MO218508H3


open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace OMA.P146057

/-! ### Part PA -/


lemma lint_of_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} {c : ℝ}
    (h0 : 0 ≤ᵐ[μ] f) (hc : 0 < c) (h : ∫ x, f x ∂μ = c) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c := by
  have hi : Integrable f μ := by
    by_contra hcon
    rw [integral_undef hcon] at h
    exact absurd h.symm hc.ne'
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0, h]

lemma lint_gamma {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t ^ (a - 1) * rexp (-(r * t)))
      = ENNReal.ofReal ((1 / r) ^ a * Real.Gamma a) := by
  apply lint_of_integral
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : (0:ℝ) < t := ht
    show (0:ℝ) ≤ _
    positivity
  · have := Real.Gamma_pos_of_pos ha
    positivity
  · exact Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr

lemma lint_gauss {n : ℕ} {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : OMA.S_mo_146057.Space n, ENNReal.ofReal (rexp (-(b * ‖x‖ ^ 2)))
      = ENNReal.ofReal ((π / b) ^ ((n:ℝ) / 2)) := by
  apply lint_of_integral
  · exact Eventually.of_forall fun x => (Real.exp_pos _).le
  · positivity
  · have := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := OMA.S_mo_146057.Space n) hb
    simpa [neg_mul] using this

/-- Gaussian moment constant. -/
noncomputable def Mom (n : ℕ) (p : ℝ) : ℝ :=
  π ^ ((n:ℝ) / 2) * Real.Gamma (((n:ℝ) + p) / 2) / Real.Gamma ((n:ℝ) / 2)

lemma Mom_pos {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 ≤ p) : 0 < Mom n p := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < Real.Gamma (((n:ℝ) + p) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h2 : 0 < Real.Gamma ((n:ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  unfold Mom
  positivity

lemma lint_moment {n : ℕ} (hn : 1 ≤ n) {p b : ℝ} (hp : 0 ≤ p) (hb : 0 < b) :
    ∫⁻ x : OMA.S_mo_146057.Space n, ENNReal.ofReal (‖x‖ ^ p * rexp (-(b * ‖x‖ ^ 2)))
      = ENNReal.ofReal (Mom n p * b ^ (-((n:ℝ) + p) / 2)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hM := Mom_pos hn hp
  apply lint_of_integral
  · exact Eventually.of_forall fun x => by
      show (0:ℝ) ≤ _
      positivity
  · positivity
  · have h := integral_fun_norm_addHaar (E := OMA.S_mo_146057.Space n) volume
      (fun r : ℝ => r ^ p * rexp (-(b * r ^ 2)))
    rw [h]
    have h1 : ∫ y in Ioi (0:ℝ), y ^ (Module.finrank ℝ (OMA.S_mo_146057.Space n) - 1) •
        (y ^ p * rexp (-(b * y ^ 2))) = b ^ (-((n:ℝ) + p) / 2) * (1 / 2) * Real.Gamma (((n:ℝ) + p) / 2) := by
      have h2 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (n:ℝ) - 1 + p) (b := b) (by norm_num)
        (by linarith) hb
      have e1 : (n:ℝ) - 1 + p + 1 = n + p := by ring
      rw [e1] at h2
      rw [← h2]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have hy' : (0:ℝ) < y := hy
      simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
      rw [Real.rpow_add hy', ← Real.rpow_natCast y (n-1), Nat.cast_sub hn]
      simp only [Nat.cast_one, Real.rpow_two, neg_mul]
      ring
    rw [h1]
    have h3 : volume.real (Metric.ball (0 : OMA.S_mo_146057.Space n) 1) = √π ^ n / Real.Gamma ((n:ℝ) / 2 + 1) := by
      rw [Measure.real, EuclideanSpace.volume_ball]
      have : 0 < Real.Gamma ((n:ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
      simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
      rw [ENNReal.toReal_ofReal (by positivity)]
    rw [h3, Real.Gamma_add_one (by positivity)]
    have h4 : √π ^ n = π ^ ((n:ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul pi_pos.le]
      congr 1; ring
    rw [h4]
    have h2 : 0 < Real.Gamma ((n:ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
    unfold Mom
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul]
    field_simp

lemma lint_scale_Ioi {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal c * g (c * t) = ∫⁻ t in Ioi (0:ℝ), g t := by
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0:ℝ)) (f := fun t => c * t)
    (f' := fun _ => c) measurableSet_Ioi
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)
    (fun x _ y _ h => by simpa [hc.ne'] using h) g
  have him : (fun t => c * t) '' Ioi (0:ℝ) = Ioi 0 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mul_pos hc hx
    · intro hy
      exact ⟨y / c, div_pos hy hc, by field_simp⟩
  rw [him, abs_of_pos hc] at h
  exact h.symm

lemma beta_aux {m : ℝ} (hm : 0 < m) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal ((x * y) ^ (m - 1)) * φ (x + y)
      = (∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (v ^ (m - 1) * (1 + v) ^ (-(2 * m)))) *
        ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (u ^ (2 * m - 1)) * φ u := by
  have h1 : ∀ x ∈ Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal ((x * y) ^ (m - 1)) * φ (x + y)
      = ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (v ^ (m - 1) * (1 + v) ^ (-(2 * m))) *
        (ENNReal.ofReal (1 + v) * (ENNReal.ofReal (((1 + v) * x) ^ (2 * m - 1)) * φ ((1 + v) * x))) := by
    intro x hx
    have hx' : (0:ℝ) < x := hx
    rw [← lint_scale_Ioi hx']
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv' : (0:ℝ) < v := hv
    have e : x + x * v = (1 + v) * x := by ring
    simp only [e]
    rw [← mul_assoc (ENNReal.ofReal x), ← mul_assoc (ENNReal.ofReal (1 + v)),
      ← mul_assoc (ENNReal.ofReal (v ^ (m - 1) * _)), ← ENNReal.ofReal_mul hx'.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    have h1v : (0:ℝ) < 1 + v := by positivity
    rw [Real.mul_rpow h1v.le hx'.le, Real.mul_rpow hx'.le (by positivity), Real.mul_rpow hx'.le hv'.le]
    have e1 : (1 + v) ^ (-(2 * m)) * (1 + v) * (1 + v) ^ (2 * m - 1) = 1 := by
      nth_rewrite 2 [← Real.rpow_one (1 + v)]
      rw [← Real.rpow_add h1v, ← Real.rpow_add h1v]
      convert Real.rpow_zero _ using 2; ring
    have e2 : x * (x ^ (m - 1) * x ^ (m - 1)) = x ^ (2 * m - 1) := by
      nth_rewrite 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx', ← Real.rpow_add hx']
      congr 1; ring
    calc x * (x ^ (m - 1) * (x ^ (m - 1) * v ^ (m - 1)))
        = (x * (x ^ (m - 1) * x ^ (m - 1))) * v ^ (m - 1) := by ring
      _ = x ^ (2 * m - 1) * v ^ (m - 1) * 1 := by rw [e2]; ring
      _ = _ := by linear_combination (-(x ^ (2 * m - 1) * v ^ (m - 1))) * e1
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_lintegral_swap]
  · rw [← lintegral_mul_const _ (by fun_prop)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv' : (0:ℝ) < v := hv
    simp only
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lint_scale_Ioi (show (0:ℝ) < 1 + v by positivity) (fun u => ENNReal.ofReal (u ^ (2 * m - 1)) * φ u)]
  · apply Measurable.aemeasurable
    fun_prop

lemma beta_const {m : ℝ} (hm : 0 < m) :
    (∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (v ^ (m - 1) * (1 + v) ^ (-(2 * m))))
      = ENNReal.ofReal (Real.Gamma m ^ 2 / Real.Gamma (2 * m)) := by
  have h := beta_aux hm (fun u => ENNReal.ofReal (rexp (-(1 * u)))) (by fun_prop)
  have hG := Real.Gamma_pos_of_pos hm
  have hG2 := Real.Gamma_pos_of_pos (show 0 < 2 * m by positivity)
  have h1 : ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (u ^ (2 * m - 1)) * ENNReal.ofReal (rexp (-(1 * u)))
      = ENNReal.ofReal (Real.Gamma (2 * m)) := by
    have := lint_gamma (a := 2 * m) (r := 1) (by positivity) one_pos
    simp only [div_one, Real.one_rpow, one_mul] at this
    rw [← this]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv' : (0:ℝ) < v := hv
    simp only
    rw [← ENNReal.ofReal_mul (by positivity), one_mul]
  have h2 : ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal ((x * y) ^ (m - 1)) *
      ENNReal.ofReal (rexp (-(1 * (x + y)))) = ENNReal.ofReal (Real.Gamma m) * ENNReal.ofReal (Real.Gamma m) := by
    have := lint_gamma (a := m) (r := 1) (by positivity) one_pos
    simp only [div_one, Real.one_rpow, one_mul] at this
    nth_rewrite 1 [← this]
    rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hx' : (0:ℝ) < x := hx
    simp only
    rw [← this, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hy' : (0:ℝ) < y := hy
    simp only
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.mul_rpow hx'.le hy'.le, one_mul, neg_add, Real.exp_add]
    congr 1; ring
  rw [h1, h2] at h
  rw [sq, ENNReal.ofReal_div_of_pos hG2, ENNReal.ofReal_mul hG.le, h, ENNReal.mul_div_cancel_right]
  · simpa using hG2
  · exact ENNReal.ofReal_ne_top

lemma beta_id {m : ℝ} (hm : 0 < m) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal ((x * y) ^ (m - 1)) * φ (x + y)
      = ENNReal.ofReal (Real.Gamma m ^ 2 / Real.Gamma (2 * m)) *
        ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (u ^ (2 * m - 1)) * φ u := by
  rw [beta_aux hm φ hφ, beta_const hm]


/-! ### Part PB -/


/-- Fourier transform of the Gaussian `exp (-τ |y|^2)` as a function of `|ξ|`. -/
noncomputable def PP (n : ℕ) (τ r : ℝ) : ℝ :=
  (π / τ) ^ ((n:ℝ) / 2) * rexp (-(π ^ 2 / τ * r ^ 2))

lemma PP_nonneg {n : ℕ} {τ r : ℝ} (hτ : 0 < τ) : 0 ≤ PP n τ r := by
  unfold PP; positivity

/-- weight -/
noncomputable def wt {n : ℕ} (s : ℝ) (ξ : OMA.S_mo_146057.Space n) : ℝ := (2 * π * ‖ξ‖) ^ s

lemma wt_nonneg {n : ℕ} (s : ℝ) (ξ : OMA.S_mo_146057.Space n) : 0 ≤ wt s ξ := by unfold wt; positivity

lemma measurable_wt {n : ℕ} (s : ℝ) : Measurable (wt s : OMA.S_mo_146057.Space n → ℝ) := by
  unfold wt; fun_prop

/-- Schwinger density -/
noncomputable def Ag (a ε τ : ℝ) : ℝ := ε ^ a * (Real.Gamma a)⁻¹ * (τ ^ (a - 1) * rexp (-(ε ^ 2 * τ)))

lemma Ag_nonneg {a ε τ : ℝ} (ha : 0 < a) (hε : 0 < ε) (hτ : 0 < τ) : 0 ≤ Ag a ε τ := by
  have := Real.Gamma_pos_of_pos ha
  unfold Ag; positivity

noncomputable def Nq (n : ℕ) : ℝ := π ^ ((n:ℝ) / 2) * Real.Gamma ((n:ℝ) / 2) / Real.Gamma (n:ℝ)

noncomputable def En (n : ℕ) (s : ℝ) : ℝ :=
  2 ^ (2 * s) * (Real.Gamma (((n:ℝ) + 2 * s) / 2) / Real.Gamma ((n:ℝ) / 2 - s)) * Nq n

lemma pair_integral {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    ∫⁻ ξ : OMA.S_mo_146057.Space n, ENNReal.ofReal (wt s ξ * (Ag ((n:ℝ) / 2 - s) 1 x * PP n x ‖ξ‖)) *
        ENNReal.ofReal (wt s ξ * (Ag ((n:ℝ) / 2 - s) 1 y * PP n y ‖ξ‖))
      = ENNReal.ofReal (2 ^ (2 * s) * (Real.Gamma ((n:ℝ) / 2 - s))⁻¹ ^ 2 * Mom n (2 * s)) *
        (ENNReal.ofReal ((x * y) ^ ((n:ℝ) / 2 - 1)) *
          ENNReal.ofReal ((x + y) ^ (-((n:ℝ) + 2 * s) / 2) * rexp (-(x + y)))) := by
  have ha : 0 < (n:ℝ) / 2 - s := by linarith
  have hG := Real.Gamma_pos_of_pos ha
  have hM := Mom_pos hn (show 0 ≤ 2 * s by positivity)
  set K : ℝ := (2 * π) ^ (2 * s) * (Real.Gamma ((n:ℝ) / 2 - s))⁻¹ ^ 2 *
    (x * y) ^ ((n:ℝ) / 2 - s - 1) * rexp (-(x + y)) * (π / x * (π / y)) ^ ((n:ℝ) / 2) with hK
  have hKp : 0 < K := by positivity
  have hb : 0 < π ^ 2 / x + π ^ 2 / y := by positivity
  have h1 : ∀ ξ : OMA.S_mo_146057.Space n, ENNReal.ofReal (wt s ξ * (Ag ((n:ℝ) / 2 - s) 1 x * PP n x ‖ξ‖)) *
        ENNReal.ofReal (wt s ξ * (Ag ((n:ℝ) / 2 - s) 1 y * PP n y ‖ξ‖)) =
      ENNReal.ofReal K * ENNReal.ofReal (‖ξ‖ ^ (2 * s) * rexp (-((π ^ 2 / x + π ^ 2 / y) * ‖ξ‖ ^ 2))) := by
    intro ξ
    have := wt_nonneg s ξ
    have := Ag_nonneg ha one_pos hx
    have := PP_nonneg (n := n) (r := ‖ξ‖) hx
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hKp.le]
    congr 1
    have e1 : wt s ξ * wt s ξ = (2 * π) ^ (2 * s) * ‖ξ‖ ^ (2 * s) := by
      unfold wt
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity),
        two_mul s, Real.rpow_add_of_nonneg (by positivity) hs.le hs.le,
        Real.mul_rpow (by positivity) (by positivity)]
    have e2 : rexp (-((π ^ 2 / x + π ^ 2 / y) * ‖ξ‖ ^ 2)) =
        rexp (-(π ^ 2 / x * ‖ξ‖ ^ 2)) * rexp (-(π ^ 2 / y * ‖ξ‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : rexp (-(x + y)) = rexp (-x) * rexp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hK, e2, e3, Real.mul_rpow hx.le hy.le,
      Real.mul_rpow (x := π / x) (y := π / y) (by positivity) (by positivity)]
    unfold Ag PP
    simp only [Real.one_rpow, one_pow, one_mul]
    linear_combination ((Real.Gamma ((n:ℝ) / 2 - s))⁻¹ * (x ^ ((n:ℝ) / 2 - s - 1) * rexp (-x)) *
      ((π / x) ^ ((n:ℝ) / 2) * rexp (-(π ^ 2 / x * ‖ξ‖ ^ 2))) *
      ((Real.Gamma ((n:ℝ) / 2 - s))⁻¹ * (y ^ ((n:ℝ) / 2 - s - 1) * rexp (-y)) *
      ((π / y) ^ ((n:ℝ) / 2) * rexp (-(π ^ 2 / y * ‖ξ‖ ^ 2))))) * e1
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_moment hn (by positivity) hb,
    ← ENNReal.ofReal_mul hKp.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have e4 : π ^ 2 / x + π ^ 2 / y = π ^ 2 * (x + y) / (x * y) := by field_simp; ring
  have hxy : 0 < x + y := by positivity
  have e5 : (2 * π) ^ (2 * s) * (x * y) ^ ((n:ℝ) / 2 - s - 1) * (π / x * (π / y)) ^ ((n:ℝ) / 2) *
      (π ^ 2 * (x + y) / (x * y)) ^ (-((n:ℝ) + 2 * s) / 2) =
      2 ^ (2 * s) * (x * y) ^ ((n:ℝ) / 2 - 1) * (x + y) ^ (-((n:ℝ) + 2 * s) / 2) := by
    have e6 : π / x * (π / y) = π * π / (x * y) := by field_simp
    rw [e6]
    have hp := pi_pos
    have hxy' : 0 < x * y := by positivity
    simp only [Real.rpow_def_of_pos (show 0 < 2 * π by positivity), Real.rpow_def_of_pos hxy',
      Real.rpow_def_of_pos (show 0 < π * π / (x * y) by positivity),
      Real.rpow_def_of_pos (show 0 < π ^ 2 * (x + y) / (x * y) by positivity),
      Real.rpow_def_of_pos (show (0:ℝ) < 2 by positivity), Real.rpow_def_of_pos hxy, ← Real.exp_add]
    rw [Real.log_div (x := π * π) (by positivity) (by positivity),
      Real.log_div (x := π ^ 2 * (x + y)) (by positivity) (by positivity),
      Real.log_mul (x := 2) (y := π) (by positivity) (by positivity), Real.log_mul (x := π ^ 2) (by positivity) (by positivity),
      Real.log_mul (x := π) (y := π) (by positivity) (by positivity), Real.log_pow]
    congr 1
    push_cast
    ring
  rw [hK, e4]
  linear_combination ((Real.Gamma ((n:ℝ) / 2 - s))⁻¹ ^ 2 * rexp (-(x + y)) * Mom n (2 * s)) * e5

lemma En_eq {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) :
    2 ^ (2 * s) * (Real.Gamma ((n:ℝ) / 2 - s))⁻¹ ^ 2 * Mom n (2 * s) *
      (Real.Gamma ((n:ℝ) / 2) ^ 2 / Real.Gamma (2 * ((n:ℝ) / 2)) * Real.Gamma ((n:ℝ) / 2 - s)) = En n s := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 - s by linarith)
  have hG2 := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 by linarith)
  have hG3 := Real.Gamma_pos_of_pos hn'
  have e : 2 * ((n:ℝ) / 2) = n := by ring
  rw [e]
  unfold En Mom Nq
  field_simp

lemma measurable_kernel {n : ℕ} (s a ε : ℝ) : Measurable (Function.uncurry (fun (ξ : OMA.S_mo_146057.Space n) (τ : ℝ) =>
    ENNReal.ofReal (wt s ξ * (Ag a ε τ * PP n τ ‖ξ‖)))) := by
  unfold Function.uncurry wt Ag PP
  fun_prop

lemma energy_lint {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) :
    ∫⁻ ξ : OMA.S_mo_146057.Space n, (∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal (wt s ξ * (Ag ((n:ℝ) / 2 - s) 1 τ * PP n τ ‖ξ‖))) ^ 2
      = ENNReal.ofReal (En n s) := by
  have ha : 0 < (n:ℝ) / 2 - s := by linarith
  have hG := Real.Gamma_pos_of_pos ha
  have hM := Mom_pos hn (show 0 ≤ 2 * s by positivity)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG2 := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 by linarith)
  have hG3 := Real.Gamma_pos_of_pos (show 0 < 2 * ((n:ℝ) / 2) by linarith)
  set g : OMA.S_mo_146057.Space n → ℝ → ℝ≥0∞ := fun ξ τ => ENNReal.ofReal (wt s ξ * (Ag ((n:ℝ) / 2 - s) 1 τ * PP n τ ‖ξ‖)) with hg
  have hgm : Measurable (Function.uncurry g) := measurable_kernel s _ _
  have hgm1 : ∀ ξ, Measurable (g ξ) := fun ξ => hgm.of_uncurry_left
  have h1 : ∀ ξ : OMA.S_mo_146057.Space n, (∫⁻ τ in Ioi (0:ℝ), g ξ τ) ^ 2 =
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ), g ξ x * g ξ y := by
    intro ξ
    rw [sq, ← lintegral_mul_const _ (hgm1 ξ)]
    apply lintegral_congr
    intro x
    rw [lintegral_const_mul _ (hgm1 ξ)]
  have hm3 : Measurable (fun p : (OMA.S_mo_146057.Space n × ℝ) × ℝ => g p.1.1 p.1.2 * g p.1.1 p.2) :=
    (hgm.comp (measurable_fst)).mul
      (hgm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  change ∫⁻ ξ : OMA.S_mo_146057.Space n, (∫⁻ τ in Ioi (0:ℝ), g ξ τ) ^ 2 = _
  simp only [h1]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    exact hm3.lintegral_prod_right'
  have h2 : ∀ x ∈ Ioi (0:ℝ), ∫⁻ ξ : OMA.S_mo_146057.Space n, ∫⁻ y in Ioi (0:ℝ), g ξ x * g ξ y =
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (2 ^ (2 * s) * (Real.Gamma ((n:ℝ) / 2 - s))⁻¹ ^ 2 * Mom n (2 * s)) *
        (ENNReal.ofReal ((x * y) ^ ((n:ℝ) / 2 - 1)) *
          ENNReal.ofReal ((x + y) ^ (-((n:ℝ) + 2 * s) / 2) * rexp (-(x + y)))) := by
    intro x hx
    rw [lintegral_lintegral_swap]
    · apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact pair_integral hn hs hsn hx hy
    · apply Measurable.aemeasurable
      have hc : Measurable (fun q : OMA.S_mo_146057.Space n × ℝ => (q.1, x)) := by fun_prop
      have h4 : Measurable (fun q : OMA.S_mo_146057.Space n × ℝ => g q.1 x) := hgm.comp hc
      have h5 : Measurable (fun q : OMA.S_mo_146057.Space n × ℝ => g q.1 q.2) := hgm
      exact h4.mul h5
  rw [setLIntegral_congr_fun measurableSet_Ioi h2]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [beta_id (show 0 < (n:ℝ) / 2 by linarith)
    (fun u => ENNReal.ofReal (u ^ (-((n:ℝ) + 2 * s) / 2) * rexp (-u))) (by fun_prop)]
  have h3 : ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (u ^ (2 * ((n:ℝ) / 2) - 1)) *
      ENNReal.ofReal (u ^ (-((n:ℝ) + 2 * s) / 2) * rexp (-u)) = ENNReal.ofReal (Real.Gamma ((n:ℝ) / 2 - s)) := by
    have := lint_gamma (r := 1) ha one_pos
    simp only [div_one, Real.one_rpow, one_mul] at this
    rw [← this]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu' : (0:ℝ) < u := hu
    simp only
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← Real.rpow_add hu']
    congr 3; ring
  rw [h3, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), En_eq hn hs hsn]


/-! ### Part PC -/


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11401ee562b9f3f3a9ede93a1fb31b0054ab481e/proofs/arxiv-2606.29993.R1.H1.lean#L131-L261 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11401ee562b9f3f3a9ede93a1fb31b0054ab481e/statements/arxiv-2606.29993.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/11401ee562b9f3f3a9ede93a1fb31b0054ab481e/reductions/arxiv-2606.29993.R1.lean
-- Credit: @dynamicwebpaige
section MinkowskiIntegral

private lemma iSup_rpow_of_pos {ι : Type*} (a : ι → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (⨆ i, a i) ^ r = ⨆ i, a i ^ r := by
  apply le_antisymm
  · have hle : ⨆ i, a i ≤ (⨆ i, a i ^ r) ^ r⁻¹ := by
      refine iSup_le (fun i => ?_)
      have h1 : a i = (a i ^ r) ^ r⁻¹ := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hr.ne', ENNReal.rpow_one]
      rw [h1]
      exact ENNReal.rpow_le_rpow (le_iSup (fun j => a j ^ r) i) (inv_nonneg.mpr hr.le)
    calc
      (⨆ i, a i) ^ r ≤ ((⨆ i, a i ^ r) ^ r⁻¹) ^ r := ENNReal.rpow_le_rpow hle hr.le
      _ = ⨆ i, a i ^ r := by
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one]
  · exact iSup_le (fun i => ENNReal.rpow_le_rpow (le_iSup a i) hr.le)

private lemma minkowski_lintegral_of_ne_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {q : ℝ} (hq : 1 < q) {K : α × β → ℝ≥0∞} (hK : Measurable K)
    (hfin : (∫⁻ x, (∫⁻ y, K (x, y) ∂ν) ^ q ∂μ) ≠ ∞) :
    (∫⁻ x, (∫⁻ y, K (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ y, (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let G : α → ℝ≥0∞ := fun x => ∫⁻ y, K (x, y) ∂ν
  have hG : Measurable G := hK.lintegral_prod_right'
  let I : ℝ≥0∞ := ∫⁻ x, G x ^ q ∂μ
  by_cases hI0 : I = 0
  · change I ^ (1 / q) ≤ _
    rw [hI0, ENNReal.zero_rpow_of_pos (div_pos one_pos hq0)]
    exact zero_le
  have hItop : I ≠ ∞ := hfin
  let q' : ℝ := q / (q - 1)
  have hqm1 : 0 < q - 1 := sub_pos.mpr hq
  have hq'0 : 0 < q' := div_pos hq0 hqm1
  have hqq' : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq, ?_⟩
    dsimp only [q']
    field_simp [hq0.ne', hqm1.ne']
    ring
  have hmul_exp : (q - 1) * q' = q := by
    dsimp only [q']
    field_simp [hqm1.ne']
  have hstep1 : I = ∫⁻ y, ∫⁻ x, K (x, y) * G x ^ (q - 1) ∂μ ∂ν := by
    have hsplit : ∀ x, G x ^ q = G x * G x ^ (q - 1) := by
      intro x
      have hqeq : q = 1 + (q - 1) := by ring
      conv_lhs => rw [hqeq]
      rw [ENNReal.rpow_add_of_nonneg 1 (q - 1) zero_le_one hqm1.le, ENNReal.rpow_one]
    have hprod_meas : Measurable (fun p : α × β => K p * G p.1 ^ (q - 1)) :=
      hK.mul ((hG.comp measurable_fst).pow_const (q - 1))
    calc
      I = ∫⁻ x, G x * G x ^ (q - 1) ∂μ := lintegral_congr hsplit
      _ = ∫⁻ x, ∫⁻ y, K (x, y) * G x ^ (q - 1) ∂ν ∂μ := by
        refine lintegral_congr (fun x => ?_)
        have hKx : Measurable (fun y => K (x, y)) :=
          hK.comp (measurable_const.prodMk measurable_id)
        exact (lintegral_mul_const (G x ^ (q - 1)) hKx).symm
      _ = ∫⁻ y, ∫⁻ x, K (x, y) * G x ^ (q - 1) ∂μ ∂ν :=
        lintegral_lintegral_swap hprod_meas.aemeasurable
  have hstep2 : I ≤ (∫⁻ y, (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q) ∂ν) * I ^ (1 / q') := by
    conv_lhs => rw [hstep1]
    have hmeas_lhs : Measurable (fun y => (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q)) :=
      ((hK.pow_const q).lintegral_prod_left').pow_const (1 / q)
    rw [← lintegral_mul_const (I ^ (1 / q')) hmeas_lhs]
    refine lintegral_mono (fun y => ?_)
    have hKy : Measurable (fun x => K (x, y)) :=
      hK.comp (measurable_id.prodMk measurable_const)
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hqq' hKy.aemeasurable
      (hG.pow_const (q - 1)).aemeasurable
    refine hholder.trans_eq ?_
    congr 2
    refine lintegral_congr (fun x => ?_)
    rw [← ENNReal.rpow_mul, hmul_exp]
  have hIq'_ne_zero : I ^ (1 / q') ≠ 0 := by
    intro hz
    have h1 := (ENNReal.rpow_eq_zero_iff.mp hz)
    rcases h1 with ⟨h0, _⟩ | ⟨ht, hneg⟩
    · exact hI0 h0
    · exact not_lt_of_ge (div_pos one_pos hq'0).le hneg
  have hIq'_ne_top : I ^ (1 / q') ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (div_nonneg zero_le_one hq'0.le) hItop
  have hI_factor : I = I ^ (1 / q) * I ^ (1 / q') := by
    rw [← ENNReal.rpow_add_of_nonneg (1 / q) (1 / q')
      (div_nonneg zero_le_one hq0.le) (div_nonneg zero_le_one hq'0.le)]
    have hsum : 1 / q + 1 / q' = 1 := by
      simpa [one_div] using hqq'.inv_add_inv_eq_one
    rw [hsum, ENNReal.rpow_one]
  change I ^ (1 / q) ≤ _
  conv_lhs at hstep2 => rw [hI_factor]
  exact (ENNReal.mul_le_mul_iff_left hIq'_ne_zero hIq'_ne_top).mp hstep2

private lemma minkowski_lintegral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
    {q : ℝ} (hq : 1 < q) {K : α × β → ℝ≥0∞} (hK : Measurable K) :
    (∫⁻ x, (∫⁻ y, K (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ y, (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
  classical
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let A : ℕ → Set α := spanningSets μ
  let B : ℕ → Set β := spanningSets ν
  let Kn : ℕ → α × β → ℝ≥0∞ := fun n p =>
    if p.1 ∈ A n ∧ p.2 ∈ B n then min (K p) (n : ℝ≥0∞) else 0
  have hKn_meas : ∀ n, Measurable (Kn n) := fun n => by
    have hset : MeasurableSet {p : α × β | p.1 ∈ A n ∧ p.2 ∈ B n} :=
      ((measurableSet_spanningSets μ n).preimage measurable_fst).inter
        ((measurableSet_spanningSets ν n).preimage measurable_snd)
    exact Measurable.ite hset (hK.min measurable_const) measurable_const
  have hKn_mono : Monotone Kn := by
    intro m n hmn p
    dsimp only [Kn]
    split_ifs with hm hn
    · exact min_le_min le_rfl (Nat.cast_le.mpr hmn)
    · exfalso
      exact hn ⟨monotone_spanningSets μ hmn hm.1, monotone_spanningSets ν hmn hm.2⟩
    · exact zero_le
    · exact le_rfl
  have hKn_le : ∀ n p, Kn n p ≤ K p := fun n p => by
    dsimp only [Kn]
    split_ifs
    · exact min_le_left _ _
    · exact zero_le
  have hKn_sup : ∀ p, (⨆ n, Kn n p) = K p := by
    intro p
    apply le_antisymm
    · exact iSup_le (fun n => hKn_le n p)
    · have hp1 : ∃ n₁, p.1 ∈ A n₁ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets μ]; trivial)
      have hp2 : ∃ n₂, p.2 ∈ B n₂ := Set.mem_iUnion.mp (by rw [iUnion_spanningSets ν]; trivial)
      obtain ⟨n₁, hn₁⟩ := hp1
      obtain ⟨n₂, hn₂⟩ := hp2
      have hmin_sup : K p = ⨆ m : ℕ, min (K p) (m : ℝ≥0∞) := by
        apply le_antisymm
        · by_cases htop : K p = ∞
          · rw [htop]
            simp only [min_eq_right le_top]
            exact ENNReal.iSup_natCast.symm.le
          · obtain ⟨m, hm⟩ := exists_nat_gt (K p).toReal
            have hKm : K p ≤ (m : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
              exact ENNReal.ofReal_le_ofReal hm.le
            calc
              K p = min (K p) (m : ℝ≥0∞) := (min_eq_left hKm).symm
              _ ≤ ⨆ k : ℕ, min (K p) (k : ℝ≥0∞) := le_iSup (fun k : ℕ => min (K p) (k : ℝ≥0∞)) m
        · exact iSup_le (fun m => min_le_left _ _)
      rw [hmin_sup]
      refine iSup_le (fun m => ?_)
      let n := max m (max n₁ n₂)
      have hmem1 : p.1 ∈ A n := monotone_spanningSets μ
        (le_trans (le_max_left n₁ n₂) (le_max_right m _)) hn₁
      have hmem2 : p.2 ∈ B n := monotone_spanningSets ν
        (le_trans (le_max_right n₁ n₂) (le_max_right m _)) hn₂
      have hmn : m ≤ n := le_max_left m _
      calc
        min (K p) (m : ℝ≥0∞) ≤ min (K p) (n : ℝ≥0∞) := min_le_min le_rfl (Nat.cast_le.mpr hmn)
        _ = Kn n p := by simp only [Kn, hmem1, hmem2, and_self, ↓reduceIte]
        _ ≤ ⨆ k, Kn k p := le_iSup (fun k => Kn k p) n
  have hKn_fin : ∀ n, (∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ) ≠ ∞ := by
    intro n
    have hbound : ∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ ≤
        ((n : ℝ≥0∞) * ν (B n)) ^ q * μ (A n) := by
      have hpt : ∀ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ≤
          (A n).indicator (fun _ => ((n : ℝ≥0∞) * ν (B n)) ^ q) x := by
        intro x
        by_cases hx : x ∈ A n
        · rw [Set.indicator_of_mem hx]
          refine ENNReal.rpow_le_rpow ?_ hq0.le
          have hy_le : ∀ y, Kn n (x, y) ≤ (B n).indicator (fun _ => (n : ℝ≥0∞)) y := by
            intro y
            by_cases hy : y ∈ B n
            · rw [Set.indicator_of_mem hy]
              simp only [Kn, hx, hy, and_self, ↓reduceIte, min_le_right]
            · rw [Set.indicator_of_notMem hy]
              simp only [Kn, hx, hy, and_false, ↓reduceIte, le_rfl]
          calc
            ∫⁻ y, Kn n (x, y) ∂ν ≤ ∫⁻ y, (B n).indicator (fun _ => (n : ℝ≥0∞)) y ∂ν :=
              lintegral_mono hy_le
            _ = (n : ℝ≥0∞) * ν (B n) := by
              rw [lintegral_indicator (measurableSet_spanningSets ν n), lintegral_const,
                Measure.restrict_apply_univ]
        · rw [Set.indicator_of_notMem hx]
          have hzero : ∀ y, Kn n (x, y) = 0 := fun y => by simp only [Kn, hx, false_and, ↓reduceIte]
          simp [hzero, ENNReal.zero_rpow_of_pos hq0]
      calc
        ∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ
            ≤ ∫⁻ x, (A n).indicator (fun _ => ((n : ℝ≥0∞) * ν (B n)) ^ q) x ∂μ :=
          lintegral_mono hpt
        _ = ((n : ℝ≥0∞) * ν (B n)) ^ q * μ (A n) := by
          rw [lintegral_indicator (measurableSet_spanningSets μ n), lintegral_const,
            Measure.restrict_apply_univ]
    have hlt : ((n : ℝ≥0∞) * ν (B n)) ^ q * μ (A n) < ∞ := by
      refine ENNReal.mul_lt_top ?_ (measure_spanningSets_lt_top μ n)
      exact ENNReal.rpow_lt_top_of_nonneg hq0.le
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) (measure_spanningSets_lt_top ν n)).ne
    exact (lt_of_le_of_lt hbound hlt).ne
  have hlhs_eq : (∫⁻ x, (∫⁻ y, K (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) =
      ⨆ n, (∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ) ^ (1 / q) := by
    rw [← iSup_rpow_of_pos _ (div_pos one_pos hq0)]
    congr 1
    have hmono_x : Monotone (fun n x => (∫⁻ y, Kn n (x, y) ∂ν) ^ q) := by
      intro m n hmn x
      exact ENNReal.rpow_le_rpow (lintegral_mono (fun y => hKn_mono hmn (x, y))) hq0.le
    have hmeas_x : ∀ n, Measurable (fun x => (∫⁻ y, Kn n (x, y) ∂ν) ^ q) := fun n =>
      ((hKn_meas n).lintegral_prod_right').pow_const q
    rw [← lintegral_iSup hmeas_x hmono_x]
    refine lintegral_congr (fun x => ?_)
    rw [← iSup_rpow_of_pos _ hq0]
    congr 1
    have hmeas_y : ∀ n, Measurable (fun y => Kn n (x, y)) := fun n =>
      (hKn_meas n).comp (measurable_const.prodMk measurable_id)
    have hmono_y : Monotone (fun n y => Kn n (x, y)) := fun m n hmn y => hKn_mono hmn (x, y)
    rw [← lintegral_iSup hmeas_y hmono_y]
    exact lintegral_congr (fun y => (hKn_sup (x, y)).symm)
  rw [hlhs_eq]
  refine iSup_le (fun n => ?_)
  calc
    (∫⁻ x, (∫⁻ y, Kn n (x, y) ∂ν) ^ q ∂μ) ^ (1 / q)
        ≤ ∫⁻ y, (∫⁻ x, Kn n (x, y) ^ q ∂μ) ^ (1 / q) ∂ν :=
      minkowski_lintegral_of_ne_top μ ν hq (hKn_meas n) (hKn_fin n)
    _ ≤ ∫⁻ y, (∫⁻ x, K (x, y) ^ q ∂μ) ^ (1 / q) ∂ν := by
      refine lintegral_mono (fun y => ?_)
      exact ENNReal.rpow_le_rpow
        (lintegral_mono (fun x => ENNReal.rpow_le_rpow (hKn_le n (x, y)) hq0.le))
        (div_nonneg zero_le_one hq0.le)

end MinkowskiIntegral

section N2

/-- L2 norm of an `ℝ≥0∞`-valued function. -/
noncomputable def N2 {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ)

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

lemma N2_mono_ae {f g : α → ℝ≥0∞} (h : ∀ᵐ x ∂μ, f x ≤ g x) : N2 μ f ≤ N2 μ g := by
  unfold N2
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
  filter_upwards [h] with x hx
  gcongr

lemma N2_mono {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) : N2 μ f ≤ N2 μ g :=
  N2_mono_ae (Eventually.of_forall h)

lemma N2_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : α → ℝ≥0∞) : N2 μ (fun x => c * f x) = c * N2 μ f := by
  unfold N2
  simp only [mul_pow]
  rw [lintegral_const_mul' _ _ (by simp [hc]), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

lemma N2_add_le {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    N2 μ (fun x => f x + g x) ≤ N2 μ f + N2 μ g := by
  have h := ENNReal.lintegral_Lp_add_le (μ := μ) (p := 2) hf.aemeasurable hg.aemeasurable (by norm_num)
  simpa [N2] using h

lemma N2_lintegral_le [SigmaFinite μ] [SigmaFinite ν] {K : α → β → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) :
    N2 μ (fun x => ∫⁻ y, K x y ∂ν) ≤ ∫⁻ y, N2 μ (fun x => K x y) ∂ν := by
  have h := minkowski_lintegral μ ν (q := 2) (by norm_num) hK
  simpa [N2, Function.uncurry] using h

lemma N2_sq (f : α → ℝ≥0∞) : N2 μ f ^ 2 = ∫⁻ x, f x ^ 2 ∂μ := by
  unfold N2
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

end N2


/-! ### Part PD -/


lemma gauss_poly {p x : ℝ} (hp : 0 ≤ p) (hx : 0 ≤ x) :
    (1 + x) ^ p * rexp (-(π ^ 2 * x ^ 2)) ≤ rexp (p ^ 2) * rexp (-(x ^ 2)) := by
  have h1 : (1 + x) ^ p ≤ rexp (x * p) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp x]) hp
  calc (1 + x) ^ p * rexp (-(π ^ 2 * x ^ 2)) ≤ rexp (x * p) * rexp (-(π ^ 2 * x ^ 2)) := by gcongr
    _ = rexp (x * p + -(π ^ 2 * x ^ 2)) := by rw [Real.exp_add]
    _ ≤ rexp (p ^ 2 + -(x ^ 2)) := by
        apply Real.exp_le_exp.2
        have h3 : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
        nlinarith [sq_nonneg (p - x), sq_nonneg x, mul_nonneg (sub_nonneg.2 h3) (sq_nonneg x), sq_nonneg p]
    _ = _ := by rw [Real.exp_add]

lemma exp_diff (A B : ℝ) : |rexp (-A) - rexp (-B)| ≤ |A - B| * (rexp (-A) + rexp (-B)) := by
  wlog h : A ≤ B generalizing A B with H
  · rw [abs_sub_comm, abs_sub_comm A B, add_comm]
    exact H B A (le_of_not_ge h)
  have h1 : rexp (-B) ≤ rexp (-A) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_sub_comm, abs_of_nonneg (by linarith)]
  have h2 : rexp (-B) = rexp (-A) * rexp (-(B - A)) := by rw [← Real.exp_add]; congr 1; ring
  have h3 := Real.add_one_le_exp (-(B - A))
  have h4 := Real.exp_pos (-A)
  have h5 := Real.exp_pos (-B)
  have h6 : rexp (-A) - rexp (-B) ≤ (B - A) * rexp (-A) := by
    rw [h2]; nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h) h5.le]

lemma scal {s x y h : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) (hh : 0 ≤ h) (h1 : x ≤ y + h)
    (h2 : y ≤ x + h) :
    x ^ s * |rexp (-(π ^ 2 * y ^ 2)) - rexp (-(π ^ 2 * x ^ 2))| ≤
      (2 * π ^ 2 * rexp ((s + 1) ^ 2)) * (h * (1 + h) ^ (s + 1)) * (rexp (-(x ^ 2)) + rexp (-(y ^ 2))) := by
  have key := exp_diff (π ^ 2 * y ^ 2) (π ^ 2 * x ^ 2)
  have hd : |π ^ 2 * y ^ 2 - π ^ 2 * x ^ 2| ≤ π ^ 2 * h * (x + y) := by
    have : π ^ 2 * y ^ 2 - π ^ 2 * x ^ 2 = π ^ 2 * ((y - x) * (x + y)) := by ring
    rw [this, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ π ^ 2),
      abs_of_nonneg (by positivity : 0 ≤ x + y), mul_assoc]
    have : |y - x| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
    gcongr
  have gx := gauss_poly (p := s + 1) (by linarith) hx
  have gy := gauss_poly (p := s + 1) (by linarith) hy
  have hh1 : (1:ℝ) ≤ (1 + h) ^ s := Real.one_le_rpow (by linarith) hs
  have ex : x ^ s * (x + y) ≤ 2 * (1 + h) ^ (s + 1) * (1 + x) ^ (s + 1) := by
    have a1 : x ^ s ≤ (1 + x) ^ s := Real.rpow_le_rpow hx (by linarith) hs
    have a2 : x + y ≤ 2 * (1 + h) * (1 + x) := by nlinarith [mul_nonneg hh hx]
    calc x ^ s * (x + y) ≤ (1 + x) ^ s * (2 * (1 + h) * (1 + x)) := by gcongr
      _ = 2 * (1 * (1 + h)) * ((1 + x) ^ s * (1 + x)) := by ring
      _ ≤ 2 * ((1 + h) ^ s * (1 + h)) * ((1 + x) ^ s * (1 + x)) := by gcongr
      _ = _ := by rw [Real.rpow_add_one (by positivity), Real.rpow_add_one (by positivity)]
  have ey : x ^ s * (x + y) ≤ 2 * (1 + h) ^ (s + 1) * (1 + y) ^ (s + 1) := by
    have a1 : x ^ s ≤ ((1 + h) * (1 + y)) ^ s :=
      Real.rpow_le_rpow hx (by nlinarith [mul_nonneg hh hy]) hs
    rw [Real.mul_rpow (by positivity) (by positivity)] at a1
    have a2 : x + y ≤ 2 * (1 + h) * (1 + y) := by nlinarith [mul_nonneg hh hy]
    calc x ^ s * (x + y) ≤ ((1 + h) ^ s * (1 + y) ^ s) * (2 * (1 + h) * (1 + y)) := by gcongr
      _ = _ := by rw [Real.rpow_add_one (by positivity), Real.rpow_add_one (by positivity)]; ring
  calc x ^ s * |rexp (-(π ^ 2 * y ^ 2)) - rexp (-(π ^ 2 * x ^ 2))|
      ≤ x ^ s * ((π ^ 2 * h * (x + y)) * (rexp (-(π ^ 2 * y ^ 2)) + rexp (-(π ^ 2 * x ^ 2)))) := by
        gcongr
        exact key.trans (by gcongr)
    _ = π ^ 2 * h * ((x ^ s * (x + y)) * rexp (-(π ^ 2 * x ^ 2)) +
          (x ^ s * (x + y)) * rexp (-(π ^ 2 * y ^ 2))) := by ring
    _ ≤ π ^ 2 * h * ((2 * (1 + h) ^ (s + 1) * (1 + x) ^ (s + 1)) * rexp (-(π ^ 2 * x ^ 2)) +
          (2 * (1 + h) ^ (s + 1) * (1 + y) ^ (s + 1)) * rexp (-(π ^ 2 * y ^ 2))) := by gcongr
    _ = π ^ 2 * h * (2 * (1 + h) ^ (s + 1)) * (((1 + x) ^ (s + 1) * rexp (-(π ^ 2 * x ^ 2))) +
          ((1 + y) ^ (s + 1) * rexp (-(π ^ 2 * y ^ 2)))) := by ring
    _ ≤ π ^ 2 * h * (2 * (1 + h) ^ (s + 1)) * ((rexp ((s + 1) ^ 2) * rexp (-(x ^ 2))) +
          (rexp ((s + 1) ^ 2) * rexp (-(y ^ 2)))) := by gcongr
    _ = _ := by ring

noncomputable def C1 (n : ℕ) (s : ℝ) : ℝ := (2 * π) ^ s * π ^ ((n:ℝ) / 2) * (2 * π ^ 2 * rexp ((s + 1) ^ 2))

lemma C1_pos (n : ℕ) (s : ℝ) : 0 < C1 n s := by unfold C1; positivity

lemma big_tau {n : ℕ} {s τ : ℝ} (hs : 0 ≤ s) (hτ : 1 ≤ τ) (ξ η : OMA.S_mo_146057.Space n) :
    wt s ξ * |PP n τ ‖ξ - η‖ - PP n τ ‖ξ‖| ≤
      C1 n s * τ ^ (s / 2 - (n:ℝ) / 2 - 1 / 2) * (‖η‖ * (1 + ‖η‖) ^ (s + 1)) *
        (rexp (-(τ⁻¹ * ‖ξ‖ ^ 2)) + rexp (-(τ⁻¹ * ‖ξ - η‖ ^ 2))) := by
  have hτ0 : 0 < τ := by linarith
  set b : ℝ := τ ^ (-(1:ℝ) / 2) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by
    rw [hb]; exact Real.rpow_le_one_of_one_le_of_nonpos hτ (by norm_num)
  have hb2 : b ^ 2 = τ⁻¹ := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
    norm_num [Real.rpow_neg_one]
  have h1 : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by simpa using norm_add_le (ξ - η) η
  have h2 : ‖ξ - η‖ ≤ ‖ξ‖ + ‖η‖ := norm_sub_le _ _
  have key := scal (s := s) (x := b * ‖ξ‖) (y := b * ‖ξ - η‖) (h := b * ‖η‖) hs (by positivity) (by positivity)
    (by positivity) (by nlinarith) (by nlinarith)
  have e1 : ∀ r : ℝ, PP n τ r = π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2)) * rexp (-(π ^ 2 * (b * r) ^ 2)) := by
    intro r
    unfold PP
    rw [Real.div_rpow pi_pos.le hτ0.le, Real.rpow_neg hτ0.le, mul_pow, hb2]
    congr 2
    field_simp
  have e2 : wt s ξ = (2 * π) ^ s * τ ^ (s / 2) * (b * ‖ξ‖) ^ s := by
    unfold wt
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hb0.le (by positivity), hb,
      ← Real.rpow_mul hτ0.le]
    have : τ ^ (s / 2) * τ ^ (-(1:ℝ) / 2 * s) = 1 := by
      rw [← Real.rpow_add hτ0]; convert Real.rpow_zero _ using 2; ring
    linear_combination (-((2 * π) ^ s * ‖ξ‖ ^ s)) * this
  have e3 : τ ^ (s / 2 - (n:ℝ) / 2 - 1 / 2) = τ ^ (s / 2) * τ ^ (-((n:ℝ) / 2)) * b := by
    rw [hb, ← Real.rpow_add hτ0, ← Real.rpow_add hτ0]; congr 1; ring
  have e4 : ∀ r : ℝ, τ⁻¹ * r ^ 2 = (b * r) ^ 2 := by intro r; rw [mul_pow, hb2]
  have h3 : b * ‖η‖ * (1 + b * ‖η‖) ^ (s + 1) ≤ b * (‖η‖ * (1 + ‖η‖) ^ (s + 1)) := by
    rw [mul_assoc]
    have : b * ‖η‖ ≤ ‖η‖ := by nlinarith [norm_nonneg η]
    gcongr
  rw [e1, e1, e2, e3, e4, e4, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2)))]
  calc _ = (2 * π) ^ s * τ ^ (s / 2) * (π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2))) * ((b * ‖ξ‖) ^ s *
        |rexp (-(π ^ 2 * (b * ‖ξ - η‖) ^ 2)) - rexp (-(π ^ 2 * (b * ‖ξ‖) ^ 2))|) := by ring
    _ ≤ (2 * π) ^ s * τ ^ (s / 2) * (π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2))) * ((2 * π ^ 2 * rexp ((s + 1) ^ 2)) *
        (b * (‖η‖ * (1 + ‖η‖) ^ (s + 1))) * (rexp (-((b * ‖ξ‖) ^ 2)) + rexp (-((b * ‖ξ - η‖) ^ 2)))) := by
        refine mul_le_mul_of_nonneg_left (key.trans ?_) (by positivity)
        gcongr
    _ = _ := by unfold C1; ring

lemma small_tau {n : ℕ} {s τ r : ℝ} (hs : 0 ≤ s) (hτ0 : 0 < τ) (hτ : τ ≤ 1) (hr : 0 ≤ r) :
    PP n τ r * (1 + r) ^ s ≤ π ^ ((n:ℝ) / 2) * rexp (s ^ 2) * τ ^ (-((n:ℝ) / 2)) * rexp (-(τ⁻¹ * r ^ 2)) := by
  set b : ℝ := τ ^ (-(1:ℝ) / 2) with hb
  have hb0 : 0 < b := by positivity
  have hb1 : 1 ≤ b := by
    rw [hb]; exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ0 hτ (by norm_num)
  have hb2 : b ^ 2 = τ⁻¹ := by
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hτ0.le]
    norm_num [Real.rpow_neg_one]
  have key := gauss_poly (p := s) (x := b * r) hs (by positivity)
  have e1 : PP n τ r = π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2)) * rexp (-(π ^ 2 * (b * r) ^ 2)) := by
    unfold PP
    rw [Real.div_rpow pi_pos.le hτ0.le, Real.rpow_neg hτ0.le, mul_pow, hb2]
    congr 2
    field_simp
  have h1 : (1 + r) ^ s ≤ (1 + b * r) ^ s :=
    Real.rpow_le_rpow (by positivity) (by nlinarith) hs
  rw [e1, show τ⁻¹ * r ^ 2 = (b * r) ^ 2 by rw [mul_pow, hb2]]
  calc _ ≤ π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2)) * rexp (-(π ^ 2 * (b * r) ^ 2)) * (1 + b * r) ^ s := by gcongr
    _ = π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2)) * ((1 + b * r) ^ s * rexp (-(π ^ 2 * (b * r) ^ 2))) := by ring
    _ ≤ π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2)) * (rexp (s ^ 2) * rexp (-((b * r) ^ 2))) := by gcongr
    _ = _ := by ring

/-! ### Part PE1 -/


/-- Rapidly decaying weight. -/
structure RD {n : ℕ} (ρ : OMA.S_mo_146057.Space n → ℝ) : Prop where
  cont : Continuous ρ
  nonneg : ∀ x, 0 ≤ ρ x
  bdd : ∃ M, ∀ x, ρ x ≤ M
  int : ∀ k : ℕ, Integrable (fun x => (1 + ‖x‖) ^ k * ρ x)

lemma rd_schwartz {n : ℕ} (ψ : SchwartzMap (OMA.S_mo_146057.Space n) ℂ) : RD (fun x => ‖ψ x‖) where
  cont := ψ.continuous.norm
  nonneg := fun x => norm_nonneg _
  bdd := by
    obtain ⟨C, hC⟩ := ψ.decay 0 0
    exact ⟨C, fun x => by simpa using hC.2 x⟩
  int := by
    intro k
    have h1 : Integrable (fun x : OMA.S_mo_146057.Space n => 2 ^ (k - 1) * (‖x‖ ^ 0 * ‖ψ x‖ + ‖x‖ ^ k * ‖ψ x‖)) :=
      ((ψ.integrable_pow_mul volume 0).add (ψ.integrable_pow_mul volume k)).const_mul _
    refine h1.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have := ψ.continuous
      exact (by fun_prop : Continuous fun x : OMA.S_mo_146057.Space n => (1 + ‖x‖) ^ k * ‖ψ x‖).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have := add_pow_le (zero_le_one' ℝ) (norm_nonneg x) k
      calc _ ≤ (2 ^ (k - 1) * (1 ^ k + ‖x‖ ^ k)) * ‖ψ x‖ := by gcongr
        _ = _ := by simp only [one_pow, pow_zero]; ring

lemma RD.lint_ne_top {n : ℕ} {ρ : OMA.S_mo_146057.Space n → ℝ} (h : RD ρ) (p : ℝ) :
    ∫⁻ x, ENNReal.ofReal (ρ x * (1 + ‖x‖) ^ p) ≠ ∞ := by
  obtain ⟨k, hk⟩ := exists_nat_ge p
  have h1 := (h.int k).lintegral_lt_top
  refine ne_top_of_le_ne_top h1.ne (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
  rw [mul_comm]
  have := h.nonneg x
  gcongr
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hk

lemma RD.N2_ne_top {n : ℕ} {ρ : OMA.S_mo_146057.Space n → ℝ} (h : RD ρ) (p : ℝ) :
    N2 volume (fun x => ENNReal.ofReal (ρ x * (1 + ‖x‖) ^ p)) ≠ ∞ := by
  obtain ⟨M, hM⟩ := h.bdd
  have hM0 : 0 ≤ M := (h.nonneg 0).trans (hM 0)
  unfold N2
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
  have h1 : ∀ x, ENNReal.ofReal (ρ x * (1 + ‖x‖) ^ p) ^ 2 ≤
      ENNReal.ofReal M * ENNReal.ofReal (ρ x * (1 + ‖x‖) ^ (2 * p)) := by
    intro x
    have h2 := h.nonneg x
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hM0]
    apply ENNReal.ofReal_le_ofReal
    have : (1 + ‖x‖) ^ (2 * p) = ((1 + ‖x‖) ^ p) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by positivity)]; norm_num
    rw [this, mul_pow, sq (ρ x), mul_assoc]
    have := hM x
    gcongr
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.lint_ne_top _)

/-- Majorant of `|FT(χ G_τ) - P_τ|`. -/
noncomputable def RR {n : ℕ} (ρ : OMA.S_mo_146057.Space n → ℝ) (τ : ℝ) (ξ : OMA.S_mo_146057.Space n) : ℝ≥0∞ :=
  if 1 ≤ τ then ∫⁻ η, ENNReal.ofReal (ρ η * |PP n τ ‖ξ - η‖ - PP n τ ‖ξ‖|)
  else (∫⁻ η, ENNReal.ofReal (ρ η * PP n τ ‖ξ - η‖)) + ENNReal.ofReal (PP n τ ‖ξ‖)

lemma measurable_RR {n : ℕ} {ρ : OMA.S_mo_146057.Space n → ℝ} (h : RD ρ) :
    Measurable (Function.uncurry (RR ρ)) := by
  have hc := h.cont.measurable
  unfold RR Function.uncurry
  refine Measurable.ite (measurableSet_le measurable_const measurable_fst) ?_ ?_
  · have : Measurable (Function.uncurry fun (p : ℝ × OMA.S_mo_146057.Space n) (η : OMA.S_mo_146057.Space n) =>
        ENNReal.ofReal (ρ η * |PP n p.1 ‖p.2 - η‖ - PP n p.1 ‖p.2‖|)) := by
      unfold Function.uncurry PP; fun_prop
    exact this.lintegral_prod_right'
  · have h1 : Measurable (Function.uncurry fun (p : ℝ × OMA.S_mo_146057.Space n) (η : OMA.S_mo_146057.Space n) =>
        ENNReal.ofReal (ρ η * PP n p.1 ‖p.2 - η‖)) := by
      unfold Function.uncurry PP; fun_prop
    have h2 : Measurable (fun p : ℝ × OMA.S_mo_146057.Space n => ENNReal.ofReal (PP n p.1 ‖p.2‖)) := by
      unfold PP; fun_prop
    have h3 : Measurable (fun p : ℝ × OMA.S_mo_146057.Space n => ∫⁻ η, ENNReal.ofReal (ρ η * PP n p.1 ‖p.2 - η‖)) :=
      h1.lintegral_prod_right'
    exact h3.add h2

lemma N2_gauss {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    N2 volume (fun ξ : OMA.S_mo_146057.Space n => ENNReal.ofReal (rexp (-(τ⁻¹ * ‖ξ‖ ^ 2)))) =
      ENNReal.ofReal ((π / 2) ^ ((n:ℝ) / 4) * τ ^ ((n:ℝ) / 4)) := by
  unfold N2
  have h1 : ∀ ξ : OMA.S_mo_146057.Space n, ENNReal.ofReal (rexp (-(τ⁻¹ * ‖ξ‖ ^ 2))) ^ 2 =
      ENNReal.ofReal (rexp (-((2 * τ⁻¹) * ‖ξ‖ ^ 2))) := by
    intro ξ
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  simp only [h1]
  rw [lint_gauss (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 2
  · field_simp
  · ring

lemma N2_sub {n : ℕ} (f : OMA.S_mo_146057.Space n → ℝ≥0∞) (η : OMA.S_mo_146057.Space n) : N2 volume (fun ξ => f (ξ - η)) = N2 volume f := by
  unfold N2
  rw [lintegral_sub_right_eq_self (fun ξ => f ξ ^ 2) η]

lemma N_big {n : ℕ} {s : ℝ} (hs : 0 < s) {ρ : OMA.S_mo_146057.Space n → ℝ} (h : RD ρ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : ℝ, 1 ≤ τ →
      N2 volume (fun ξ => ENNReal.ofReal (wt s ξ) * RR ρ τ ξ) ≤
        ENNReal.ofReal (D * τ ^ (s / 2 - (n:ℝ) / 4 - 1 / 2)) := by
  have hc := h.cont.measurable
  set I := ∫⁻ x, ENNReal.ofReal (ρ x * (1 + ‖x‖) ^ (s + 2)) with hI
  have hIt : I ≠ ∞ := h.lint_ne_top _
  refine ⟨I.toReal * (C1 n s * (2 * (π / 2) ^ ((n:ℝ) / 4))), by have := C1_pos n s; positivity, ?_⟩
  intro τ hτ
  have hτ0 : 0 < τ := by linarith
  have hC1 := C1_pos n s
  have e1 : ∀ ξ : OMA.S_mo_146057.Space n, ENNReal.ofReal (wt s ξ) * RR ρ τ ξ =
      ∫⁻ η, ENNReal.ofReal (wt s ξ * (ρ η * |PP n τ ‖ξ - η‖ - PP n τ ‖ξ‖|)) := by
    intro ξ
    unfold RR
    rw [if_pos hτ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr; intro η
    rw [ENNReal.ofReal_mul (wt_nonneg s ξ)]
  simp only [e1]
  have hm : Measurable (Function.uncurry fun (ξ η : OMA.S_mo_146057.Space n) =>
      ENNReal.ofReal (wt s ξ * (ρ η * |PP n τ ‖ξ - η‖ - PP n τ ‖ξ‖|))) := by
    unfold Function.uncurry PP wt; fun_prop
  refine (N2_lintegral_le hm).trans ?_
  set G : OMA.S_mo_146057.Space n → ℝ≥0∞ := fun ξ => ENNReal.ofReal (rexp (-(τ⁻¹ * ‖ξ‖ ^ 2))) with hG
  have hGm : Measurable G := by rw [hG]; fun_prop
  have h1 : ∀ η : OMA.S_mo_146057.Space n, N2 volume (fun ξ => ENNReal.ofReal (wt s ξ * (ρ η * |PP n τ ‖ξ - η‖ - PP n τ ‖ξ‖|))) ≤
      ENNReal.ofReal (ρ η * (1 + ‖η‖) ^ (s + 2)) * (ENNReal.ofReal (C1 n s * τ ^ (s / 2 - (n:ℝ) / 2 - 1 / 2)) *
        (2 * N2 volume G)) := by
    intro η
    have hρ := h.nonneg η
    calc _ ≤ N2 volume (fun ξ => ENNReal.ofReal (ρ η * (1 + ‖η‖) ^ (s + 2) *
            (C1 n s * τ ^ (s / 2 - (n:ℝ) / 2 - 1 / 2))) * (G ξ + G (ξ - η))) := by
          apply N2_mono
          intro ξ
          rw [hG, ← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h2 := big_tau hs.le hτ ξ η
          have h3 : ‖η‖ * (1 + ‖η‖) ^ (s + 1) ≤ (1 + ‖η‖) ^ (s + 2) := by
            have : s + 2 = s + 1 + 1 := by ring
            rw [this, Real.rpow_add_one (by positivity) (s + 1), mul_comm]
            gcongr
            linarith
          calc _ = ρ η * (wt s ξ * |PP n τ ‖ξ - η‖ - PP n τ ‖ξ‖|) := by ring
            _ ≤ ρ η * (C1 n s * τ ^ (s / 2 - (n:ℝ) / 2 - 1 / 2) * ((1 + ‖η‖) ^ (s + 2)) *
              (rexp (-(τ⁻¹ * ‖ξ‖ ^ 2)) + rexp (-(τ⁻¹ * ‖ξ - η‖ ^ 2)))) := by
                refine mul_le_mul_of_nonneg_left (h2.trans ?_) hρ
                gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (ρ η * (1 + ‖η‖) ^ (s + 2) * (C1 n s * τ ^ (s / 2 - (n:ℝ) / 2 - 1 / 2))) *
            N2 volume (fun ξ => G ξ + G (ξ - η)) := N2_const_mul ENNReal.ofReal_ne_top _
      _ ≤ ENNReal.ofReal (ρ η * (1 + ‖η‖) ^ (s + 2) * (C1 n s * τ ^ (s / 2 - (n:ℝ) / 2 - 1 / 2))) *
            (2 * N2 volume G) := by
          gcongr
          refine (N2_add_le hGm (by fun_prop)).trans ?_
          rw [N2_sub, two_mul]
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_mul_const _ (by fun_prop), ← hI, N2_gauss hτ0]
  rw [← ENNReal.ofReal_toReal hIt, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  apply le_of_eq
  congr 1
  have : τ ^ (s / 2 - (n:ℝ) / 4 - 1 / 2) = τ ^ (s / 2 - (n:ℝ) / 2 - 1 / 2) * τ ^ ((n:ℝ) / 4) := by
    rw [← Real.rpow_add hτ0]; congr 1; ring
  rw [this]; ring

/-! ### Part PE2 -/


lemma N2_wtPP {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : ℝ, 0 < τ →
      N2 volume (fun ξ : OMA.S_mo_146057.Space n => ENNReal.ofReal (wt s ξ) * ENNReal.ofReal (PP n τ ‖ξ‖)) ≤
        ENNReal.ofReal (D * τ ^ (s / 2 - (n:ℝ) / 4)) := by
  have hM := Mom_pos hn (show 0 ≤ 2 * s by positivity)
  set K : ℝ := (2 * π) ^ (2 * s) * π ^ (n:ℝ) * Mom n (2 * s) * (2 * π ^ 2) ^ (-((n:ℝ) + 2 * s) / 2) with hK
  have hKp : 0 < K := by positivity
  refine ⟨K ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro τ hτ
  unfold N2
  have h1 : ∀ ξ : OMA.S_mo_146057.Space n, (ENNReal.ofReal (wt s ξ) * ENNReal.ofReal (PP n τ ‖ξ‖)) ^ 2 =
      ENNReal.ofReal ((2 * π) ^ (2 * s) * (π / τ) ^ (n:ℝ)) *
        ENNReal.ofReal (‖ξ‖ ^ (2 * s) * rexp (-((2 * π ^ 2 / τ) * ‖ξ‖ ^ 2))) := by
    intro ξ
    have h2 := wt_nonneg s ξ
    have h3 := PP_nonneg (n := n) (r := ‖ξ‖) hτ
    rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : wt s ξ ^ 2 = (2 * π) ^ (2 * s) * ‖ξ‖ ^ (2 * s) := by
      unfold wt
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; push_cast; ring
    have e2 : rexp (-((2 * π ^ 2 / τ) * ‖ξ‖ ^ 2)) = rexp (-(π ^ 2 / τ * ‖ξ‖ ^ 2)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : (π / τ) ^ (n:ℝ) = ((π / τ) ^ ((n:ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [mul_pow, e1, e2, e3]
    unfold PP
    ring
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_moment hn (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  apply le_of_eq
  congr 1
  have e4 : τ ^ (s / 2 - (n:ℝ) / 4) = (τ ^ (s - (n:ℝ) / 2)) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul hτ.le]; congr 1; ring
  rw [e4, ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  have e5 : (2 * π ^ 2 / τ) ^ (-((n:ℝ) + 2 * s) / 2) =
      (2 * π ^ 2) ^ (-((n:ℝ) + 2 * s) / 2) * τ ^ (((n:ℝ) + 2 * s) / 2) := by
    rw [Real.div_rpow (by positivity) hτ.le, div_eq_mul_inv, ← Real.rpow_neg hτ.le]
    congr 2; ring
  have e6 : (π / τ) ^ (n:ℝ) = π ^ (n:ℝ) * τ ^ (-(n:ℝ)) := by
    rw [Real.div_rpow pi_pos.le hτ.le, div_eq_mul_inv, ← Real.rpow_neg hτ.le]
  have e7 : τ ^ (-(n:ℝ)) * τ ^ (((n:ℝ) + 2 * s) / 2) = τ ^ (s - (n:ℝ) / 2) := by
    rw [← Real.rpow_add hτ]; congr 1; ring
  rw [e5, e6, hK, ← e7]
  ring

lemma N_small {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) {ρ : OMA.S_mo_146057.Space n → ℝ} (h : RD ρ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ τ : ℝ, 0 < τ → τ < 1 →
      N2 volume (fun ξ => ENNReal.ofReal (wt s ξ) * RR ρ τ ξ) ≤
        ENNReal.ofReal (D + D * τ ^ (s / 2 - (n:ℝ) / 4)) := by
  have hc := h.cont.measurable
  obtain ⟨D1, hD1, hD1'⟩ := N2_wtPP hn hs
  set J := N2 volume (fun x => ENNReal.ofReal (ρ x * (1 + ‖x‖) ^ s)) with hJ
  have hJt : J ≠ ∞ := h.N2_ne_top _
  set D2 : ℝ := (2 * π) ^ s * (π ^ (n:ℝ) * rexp (s ^ 2)) * J.toReal with hD2
  have hD2' : 0 ≤ D2 := by positivity
  refine ⟨D1 + D2, by positivity, ?_⟩
  intro τ hτ0 hτ1
  have hstep : N2 volume (fun ξ => ENNReal.ofReal (wt s ξ) * RR ρ τ ξ) ≤
      ENNReal.ofReal D2 + ENNReal.ofReal (D1 * τ ^ (s / 2 - (n:ℝ) / 4)) := by
    have hm : Measurable (Function.uncurry fun (ξ η : OMA.S_mo_146057.Space n) =>
        ENNReal.ofReal (wt s ξ * (ρ (ξ - η) * PP n τ ‖η‖))) := by
      unfold Function.uncurry PP wt; fun_prop
    have e1 : ∀ ξ : OMA.S_mo_146057.Space n, ENNReal.ofReal (wt s ξ) * RR ρ τ ξ =
        (∫⁻ η, ENNReal.ofReal (wt s ξ * (ρ (ξ - η) * PP n τ ‖η‖))) +
          ENNReal.ofReal (wt s ξ) * ENNReal.ofReal (PP n τ ‖ξ‖) := by
      intro ξ
      unfold RR
      rw [if_neg (not_le.2 hτ1), mul_add]
      congr 1
      rw [← lintegral_sub_left_eq_self (fun η => ENNReal.ofReal (ρ η * PP n τ ‖ξ - η‖)) ξ,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr; intro η
      rw [ENNReal.ofReal_mul (wt_nonneg s ξ), sub_sub_cancel]
    simp only [e1]
    refine (N2_add_le ?_ ?_).trans (add_le_add ?_ (hD1' τ hτ0))
    · exact hm.lintegral_prod_right'
    · unfold wt PP; fun_prop
    refine (N2_lintegral_le hm).trans ?_
    have h1 : ∀ η : OMA.S_mo_146057.Space n, N2 volume (fun ξ => ENNReal.ofReal (wt s ξ * (ρ (ξ - η) * PP n τ ‖η‖))) ≤
        ENNReal.ofReal ((2 * π) ^ s * (π ^ ((n:ℝ) / 2) * rexp (s ^ 2) * τ ^ (-((n:ℝ) / 2)))) *
          ENNReal.ofReal (rexp (-(τ⁻¹ * ‖η‖ ^ 2))) * J := by
      intro η
      calc _ ≤ N2 volume (fun ξ => (ENNReal.ofReal ((2 * π) ^ s * (π ^ ((n:ℝ) / 2) * rexp (s ^ 2) * τ ^ (-((n:ℝ) / 2)))) *
          ENNReal.ofReal (rexp (-(τ⁻¹ * ‖η‖ ^ 2)))) * (fun x => ENNReal.ofReal (ρ x * (1 + ‖x‖) ^ s)) (ξ - η)) := by
            apply N2_mono
            intro ξ
            have hρ := h.nonneg (ξ - η)
            have hP := PP_nonneg (n := n) (r := ‖η‖) hτ0
            simp only
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have h2 := small_tau (n := n) hs.le hτ0 hτ1.le (norm_nonneg η)
            have h3 : wt s ξ ≤ (2 * π) ^ s * ((1 + ‖ξ - η‖) ^ s * (1 + ‖η‖) ^ s) := by
              unfold wt
              rw [Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (x := 1 + ‖ξ - η‖) (by positivity) (by positivity)]
              have h4 : ‖ξ‖ ≤ ‖ξ - η‖ + ‖η‖ := by simpa using norm_add_le (ξ - η) η
              gcongr
              nlinarith [mul_nonneg (norm_nonneg (ξ - η)) (norm_nonneg η)]
            calc _ ≤ ((2 * π) ^ s * ((1 + ‖ξ - η‖) ^ s * (1 + ‖η‖) ^ s)) * (ρ (ξ - η) * PP n τ ‖η‖) := by gcongr
              _ = (2 * π) ^ s * (ρ (ξ - η) * (1 + ‖ξ - η‖) ^ s) * (PP n τ ‖η‖ * (1 + ‖η‖) ^ s) := by ring
              _ ≤ (2 * π) ^ s * (ρ (ξ - η) * (1 + ‖ξ - η‖) ^ s) * (π ^ ((n:ℝ) / 2) * rexp (s ^ 2) * τ ^ (-((n:ℝ) / 2)) * rexp (-(τ⁻¹ * ‖η‖ ^ 2))) := by gcongr
              _ = _ := by ring
        _ = _ := by
            rw [N2_const_mul (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
              N2_sub (fun x => ENNReal.ofReal (ρ x * (1 + ‖x‖) ^ s)) η]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_mul_const' _ _ hJt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_gauss (by positivity)]
    rw [← ENNReal.ofReal_toReal hJt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq
    congr 1
    have e2 : (π / τ⁻¹) ^ ((n:ℝ) / 2) = π ^ ((n:ℝ) / 2) * τ ^ ((n:ℝ) / 2) := by
      rw [div_inv_eq_mul, Real.mul_rpow pi_pos.le hτ0.le]
    have e3 : τ ^ (-((n:ℝ) / 2)) * τ ^ ((n:ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hτ0]; convert Real.rpow_zero _ using 2; ring
    have e4 : π ^ (n:ℝ) = π ^ ((n:ℝ) / 2) * π ^ ((n:ℝ) / 2) := by
      rw [← Real.rpow_add pi_pos]; congr 1; ring
    rw [e2, hD2, e4]
    linear_combination ((2 * π) ^ s * (π ^ ((n:ℝ) / 2) * rexp (s ^ 2)) * π ^ ((n:ℝ) / 2) * J.toReal) * e3
  refine hstep.trans ?_
  rw [← ENNReal.ofReal_add hD2' (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have : 0 < τ ^ (s / 2 - (n:ℝ) / 4) := by positivity
  nlinarith [mul_nonneg hD2' this.le]

/-- Uniform bound for the majorant. -/
lemma N_all {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) {ρ : OMA.S_mo_146057.Space n → ℝ} (h : RD ρ) :
    ∃ D κ : ℝ, 0 ≤ D ∧ 0 < κ ∧ κ < (n:ℝ) / 4 - s / 2 ∧ ∀ τ : ℝ, 0 < τ →
      N2 volume (fun ξ => ENNReal.ofReal (wt s ξ) * RR ρ τ ξ) ≤
        ENNReal.ofReal (D * τ ^ (s / 2 - (n:ℝ) / 4 - κ)) := by
  obtain ⟨D1, hD1, h1⟩ := N_big hs h
  obtain ⟨D2, hD2, h2⟩ := N_small hn hs h
  set κ := min (1 / 2 : ℝ) (((n:ℝ) / 4 - s / 2) / 2) with hκ
  have hκ1 : κ ≤ 1 / 2 := min_le_left _ _
  have hκ2 : κ ≤ ((n:ℝ) / 4 - s / 2) / 2 := min_le_right _ _
  have hκ0 : 0 < κ := lt_min (by norm_num) (by linarith)
  refine ⟨D1 + 2 * D2, κ, by positivity, hκ0, by linarith, ?_⟩
  intro τ hτ
  have hT : 0 < τ ^ (s / 2 - (n:ℝ) / 4 - κ) := by positivity
  by_cases h3 : 1 ≤ τ
  · refine (h1 τ h3).trans (ENNReal.ofReal_le_ofReal ?_)
    have : τ ^ (s / 2 - (n:ℝ) / 4 - 1 / 2) ≤ τ ^ (s / 2 - (n:ℝ) / 4 - κ) :=
      Real.rpow_le_rpow_of_exponent_le h3 (by linarith)
    calc _ ≤ D1 * τ ^ (s / 2 - (n:ℝ) / 4 - κ) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hD2 hT.le]
  · have h4 : τ < 1 := not_le.1 h3
    refine (h2 τ hτ h4).trans (ENNReal.ofReal_le_ofReal ?_)
    have a1 : 1 ≤ τ ^ (s / 2 - (n:ℝ) / 4 - κ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hτ h4.le (by linarith)
    have a2 : τ ^ (s / 2 - (n:ℝ) / 4) ≤ τ ^ (s / 2 - (n:ℝ) / 4 - κ) :=
      Real.rpow_le_rpow_of_exponent_ge hτ h4.le (by linarith)
    nlinarith [mul_nonneg hD1 hT.le, mul_le_mul_of_nonneg_left a1 hD2, mul_le_mul_of_nonneg_left a2 hD2]

/-! ### Part PF -/


lemma osc_norm {n : ℕ} (x ξ : OMA.S_mo_146057.Space n) : ‖OMA.S_mo_146057.oscillation x ξ‖ = 1 := by
  unfold OMA.S_mo_146057.oscillation
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

lemma osc_add {n : ℕ} (x y ξ : OMA.S_mo_146057.Space n) : OMA.S_mo_146057.oscillation (x + y) ξ = OMA.S_mo_146057.oscillation x ξ * OMA.S_mo_146057.oscillation y ξ := by
  unfold OMA.S_mo_146057.oscillation
  rw [← Complex.exp_add, inner_add_left]; congr 1; push_cast; ring

lemma osc_sub_right {n : ℕ} (x ξ η : OMA.S_mo_146057.Space n) : OMA.S_mo_146057.oscillation x (ξ - η) = OMA.S_mo_146057.oscillation x ξ * OMA.S_mo_146057.oscillation (-x) η := by
  unfold OMA.S_mo_146057.oscillation
  rw [← Complex.exp_add, inner_sub_right, inner_neg_left]; congr 1; push_cast; ring

lemma osc_neg_mul {n : ℕ} (x ξ : OMA.S_mo_146057.Space n) : OMA.S_mo_146057.oscillation (-x) ξ * OMA.S_mo_146057.oscillation x ξ = 1 := by
  unfold OMA.S_mo_146057.oscillation
  rw [← Complex.exp_add, inner_neg_left, ← Complex.exp_zero]; congr 1; push_cast; ring

lemma osc_cont {n : ℕ} : Continuous (fun p : OMA.S_mo_146057.Space n × OMA.S_mo_146057.Space n => OMA.S_mo_146057.oscillation p.1 p.2) := by
  unfold OMA.S_mo_146057.oscillation
  fun_prop

lemma osc_cont' {n : ℕ} {X : Type*} [TopologicalSpace X] {f g : X → OMA.S_mo_146057.Space n} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun p => OMA.S_mo_146057.oscillation (f p) (g p)) :=
  osc_cont.comp (hf.prodMk hg)

lemma fourier_osc {n : ℕ} (f : OMA.S_mo_146057.Space n → ℂ) (ξ : OMA.S_mo_146057.Space n) :
    FourierTransform.fourier f ξ = ∫ y, f y * OMA.S_mo_146057.oscillation (-y) ξ := by
  rw [Real.fourier_eq']
  apply integral_congr_ae; refine Eventually.of_forall fun y => ?_
  simp only [smul_eq_mul]
  unfold OMA.S_mo_146057.oscillation
  rw [mul_comm]
  congr 2
  rw [inner_neg_left]; push_cast; ring

lemma fourierInv_osc {n : ℕ} (f : OMA.S_mo_146057.Space n → ℂ) (x : OMA.S_mo_146057.Space n) :
    FourierTransformInv.fourierInv f x = ∫ ξ, f ξ * OMA.S_mo_146057.oscillation x ξ := by
  rw [Real.fourierInv_eq']
  apply integral_congr_ae; refine Eventually.of_forall fun y => ?_
  simp only [smul_eq_mul]
  unfold OMA.S_mo_146057.oscillation
  rw [mul_comm]
  congr 2
  rw [real_inner_comm]; push_cast; ring

lemma integrable_gauss {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (c : OMA.S_mo_146057.Space n) :
    Integrable (fun x : OMA.S_mo_146057.Space n => rexp (-(τ * ‖x - c‖ ^ 2))) := by
  have h : Integrable (fun x : OMA.S_mo_146057.Space n => rexp (-(τ * ‖x‖ ^ 2))) := by
    by_contra hcon
    have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := OMA.S_mo_146057.Space n) hτ
    simp only [neg_mul] at h1
    rw [integral_undef hcon] at h1
    have : 0 < (π / τ) ^ ((Module.finrank ℝ (OMA.S_mo_146057.Space n) : ℝ) / 2) := by positivity
    linarith
  exact h.comp_sub_right c

lemma fourier_gauss {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (c ξ : OMA.S_mo_146057.Space n) :
    ∫ x : OMA.S_mo_146057.Space n, (rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ = OMA.S_mo_146057.oscillation (-c) ξ * (PP n τ ‖ξ‖ : ℂ) := by
  have h0 : ∫ x : OMA.S_mo_146057.Space n, (rexp (-(τ * ‖x‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ = (PP n τ ‖ξ‖ : ℂ) := by
    have h := fourier_gaussian_innerProductSpace (V := OMA.S_mo_146057.Space n) (b := (τ:ℂ)) (by simpa using hτ) ξ
    rw [fourier_osc] at h
    have h2 : ∀ x : OMA.S_mo_146057.Space n, (rexp (-(τ * ‖x‖ ^ 2)) : ℂ) = Complex.exp (-(τ:ℂ) * (‖x‖:ℂ) ^ 2) := by
      intro x; push_cast; congr 1; ring
    simp only [h2]
    rw [h]
    unfold PP
    push_cast
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    congr 2; ring
  rw [← h0, ← integral_const_mul,
    ← integral_add_right_eq_self (fun x : OMA.S_mo_146057.Space n => (rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ) c]
  apply integral_congr_ae; refine Eventually.of_forall fun x => ?_
  simp only [add_sub_cancel_right]
  rw [neg_add, osc_add]; ring

/-- the convolution formula -/
lemma conv_formula {n : ℕ} {g ψ : OMA.S_mo_146057.Space n → ℂ} (hψ : Integrable ψ) (hψc : Continuous ψ)
    (hinv : ∀ x, g x = ∫ η, ψ η * OMA.S_mo_146057.oscillation x η) {τ : ℝ} (hτ : 0 < τ) (c ξ : OMA.S_mo_146057.Space n) :
    ∫ x : OMA.S_mo_146057.Space n, g x * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ) =
      OMA.S_mo_146057.oscillation (-c) ξ * ∫ η, ψ η * OMA.S_mo_146057.oscillation c η * (PP n τ ‖ξ - η‖ : ℂ) := by
  have hG := integrable_gauss hτ c
  have hF : Integrable (Function.uncurry fun (x η : OMA.S_mo_146057.Space n) =>
      (ψ η * OMA.S_mo_146057.oscillation x η) * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ)) (volume.prod volume) := by
    have h1 := hG.mul_prod hψ.norm
    refine h1.mono' ?_ (Eventually.of_forall fun p => ?_)
    · apply Continuous.aestronglyMeasurable
      have o1 := osc_cont' (n := n) (X := OMA.S_mo_146057.Space n × OMA.S_mo_146057.Space n) continuous_fst continuous_snd
      have o2 := osc_cont' (n := n) (X := OMA.S_mo_146057.Space n × OMA.S_mo_146057.Space n) (f := fun p => -p.1) (g := fun _ => ξ) (by fun_prop) (by fun_prop)
      unfold Function.uncurry
      fun_prop
    · unfold Function.uncurry
      simp only [norm_mul, osc_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [mul_comm]
  have e1 : ∀ x : OMA.S_mo_146057.Space n, g x * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ) =
      ∫ η, (ψ η * OMA.S_mo_146057.oscillation x η) * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ) := by
    intro x; rw [integral_mul_const, hinv x]
  simp only [e1]
  rw [integral_integral_swap hF, ← integral_const_mul]
  apply integral_congr_ae; refine Eventually.of_forall fun η => ?_
  have e2 : ∀ x : OMA.S_mo_146057.Space n, (ψ η * OMA.S_mo_146057.oscillation x η) * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ) =
      ψ η * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) (ξ - η)) := by
    intro x; rw [osc_sub_right, neg_neg]; ring
  simp only [e2]
  rw [integral_const_mul, fourier_gauss hτ, osc_sub_right, neg_neg]
  ring

lemma schwinger {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {y : ℝ} :
    (ε / (ε ^ 2 + y ^ 2)) ^ a = ∫ τ in Ioi (0:ℝ), Ag a ε τ * rexp (-(τ * y ^ 2)) := by
  have hG := Real.Gamma_pos_of_pos ha
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha (show 0 < ε ^ 2 + y ^ 2 by positivity)
  have h1 : ∀ τ : ℝ, Ag a ε τ * rexp (-(τ * y ^ 2)) =
      (ε ^ a * (Real.Gamma a)⁻¹) * (τ ^ (a - 1) * rexp (-((ε ^ 2 + y ^ 2) * τ))) := by
    intro τ
    have : rexp (-((ε ^ 2 + y ^ 2) * τ)) = rexp (-(ε ^ 2 * τ)) * rexp (-(τ * y ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; unfold Ag; ring
  simp only [h1]
  rw [integral_const_mul, h, div_eq_mul_one_div, Real.mul_rpow hε.le (by positivity)]
  field_simp

lemma integrable_Ag {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) : IntegrableOn (Ag a ε) (Ioi 0) := by
  have hG := Real.Gamma_pos_of_pos ha
  by_contra hcon
  have h := schwinger ha hε (y := 0)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, neg_zero, Real.exp_zero, mul_one, add_zero] at h
  rw [integral_undef hcon] at h
  have : 0 < (ε / ε ^ 2) ^ a := by positivity
  linarith

lemma fourier_bubble {n : ℕ} {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) {g : OMA.S_mo_146057.Space n → ℂ} (hg : Integrable g)
    (hgc : Continuous g) (c ξ : OMA.S_mo_146057.Space n) :
    IntegrableOn (fun τ : ℝ => (Ag a ε τ : ℂ) * ∫ x : OMA.S_mo_146057.Space n, g x * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ)) (Ioi 0) ∧
    ∫ x : OMA.S_mo_146057.Space n, (g x * (((ε / (ε ^ 2 + ‖x - c‖ ^ 2)) ^ a : ℝ) : ℂ)) * OMA.S_mo_146057.oscillation (-x) ξ =
      ∫ τ in Ioi (0:ℝ), (Ag a ε τ : ℂ) * ∫ x : OMA.S_mo_146057.Space n, g x * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ) := by
  have hF : Integrable (Function.uncurry fun (x : OMA.S_mo_146057.Space n) (τ : ℝ) =>
      (Ag a ε τ : ℂ) * (g x * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ)))
        (volume.prod (volume.restrict (Ioi 0))) := by
    have h1 := hg.norm.mul_prod (integrable_Ag ha hε)
    refine h1.mono' ?_ ?_
    · apply Measurable.aestronglyMeasurable
      have o2 := (osc_cont' (n := n) (X := OMA.S_mo_146057.Space n × ℝ) (f := fun p => -p.1) (g := fun _ => ξ) (by fun_prop) (by fun_prop)).measurable
      have := hgc.measurable
      unfold Function.uncurry Ag
      fun_prop
    · have h2 : ∀ᵐ z ∂((volume : Measure (OMA.S_mo_146057.Space n)).prod (volume.restrict (Ioi (0:ℝ)))), z.2 ∈ Ioi (0:ℝ) :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [h2] with z hz
      have hz' : (0:ℝ) < z.2 := hz
      have hA := Ag_nonneg ha hε hz'
      unfold Function.uncurry
      simp only [norm_mul, osc_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [abs_of_nonneg hA, mul_comm]
      have : rexp (-(z.2 * ‖z.1 - c‖ ^ 2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : 0 ≤ z.2 * ‖z.1 - c‖ ^ 2 := by positivity
        linarith
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg _) this
  have e1 : ∀ x : OMA.S_mo_146057.Space n, (g x * (((ε / (ε ^ 2 + ‖x - c‖ ^ 2)) ^ a : ℝ) : ℂ)) * OMA.S_mo_146057.oscillation (-x) ξ =
      ∫ τ in Ioi (0:ℝ), (Ag a ε τ : ℂ) * (g x * ((rexp (-(τ * ‖x - c‖ ^ 2)) : ℂ) * OMA.S_mo_146057.oscillation (-x) ξ)) := by
    intro x
    rw [schwinger ha hε, ← integral_complex_ofReal]
    rw [← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae; refine Eventually.of_forall fun τ => ?_
    simp only
    push_cast; ring
  constructor
  · have h3 := hF.integral_prod_right
    refine h3.congr (Eventually.of_forall fun τ => ?_)
    simp only [Function.uncurry]
    rw [integral_const_mul]
  simp only [e1]
  rw [integral_integral_swap hF]
  apply integral_congr_ae; refine Eventually.of_forall fun τ => ?_
  simp only
  rw [integral_const_mul]

lemma PP_bdd {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : ∃ C, ∀ τ : ℝ, 0 < τ → PP n τ r ≤ C := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set p : ℝ := (n:ℝ) / 2 with hp
  have hp0 : 0 < p := by positivity
  refine ⟨(p / (π * r ^ 2)) ^ p, fun τ hτ => ?_⟩
  unfold PP
  rw [← hp]
  have h1 : π / τ = p / (π * r ^ 2) * (π ^ 2 / τ * r ^ 2 / p) := by field_simp
  have h2 : (π ^ 2 / τ * r ^ 2 / p) ^ p ≤ rexp (π ^ 2 / τ * r ^ 2) := by
    calc _ ≤ (rexp (π ^ 2 / τ * r ^ 2 / p)) ^ p :=
          Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (π ^ 2 / τ * r ^ 2 / p)]) hp0.le
      _ = _ := by rw [← Real.exp_mul]; congr 1; field_simp
  rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.exp_neg]
  have h3 := Real.exp_pos (π ^ 2 / τ * r ^ 2)
  rw [mul_assoc]
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [← div_eq_mul_inv, div_le_one h3]
  exact h2

lemma integrable_AgPP {n : ℕ} (hn : 1 ≤ n) {a ε r : ℝ} (ha : 0 < a) (hε : 0 < ε) (hr : 0 < r) :
    IntegrableOn (fun τ => Ag a ε τ * PP n τ r) (Ioi 0) := by
  obtain ⟨C, hC⟩ := PP_bdd hn hr
  refine ((integrable_Ag ha hε).mul_const C).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold Ag PP; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    have h1 := Ag_nonneg ha hε hτ
    have h2 := PP_nonneg (n := n) (r := r) hτ
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hC τ hτ) h1

/-! ### Part PG -/


/-- Fourier transform of the centred bubble. -/
noncomputable def FF (n : ℕ) (s ε : ℝ) (ξ : OMA.S_mo_146057.Space n) : ℝ :=
  ∫ τ in Ioi (0:ℝ), Ag ((n:ℝ) / 2 - s) ε τ * PP n τ ‖ξ‖

noncomputable def bub {n : ℕ} (s ε : ℝ) (c x : OMA.S_mo_146057.Space n) : ℝ :=
  (ε / (ε ^ 2 + ‖x - c‖ ^ 2)) ^ ((n:ℝ) / 2 - s)

/-- Data of a cutoff and its Fourier transform. -/
structure CD {n : ℕ} (g ψ : OMA.S_mo_146057.Space n → ℂ) : Prop where
  gi : Integrable g
  gc : Continuous g
  psi : Integrable ψ
  psc : Continuous ψ
  rd : RD (fun x => ‖ψ x‖)
  inv : ∀ x, g x = ∫ η, ψ η * OMA.S_mo_146057.oscillation x η

lemma PP_le {n : ℕ} {τ r : ℝ} (hτ : 0 < τ) : PP n τ r ≤ (π / τ) ^ ((n:ℝ) / 2) := by
  unfold PP
  refine mul_le_of_le_one_right (by positivity) ?_
  rw [Real.exp_le_one_iff]
  have : 0 ≤ π ^ 2 / τ * r ^ 2 := by positivity
  linarith

lemma T_bound {n : ℕ} {g ψ : OMA.S_mo_146057.Space n → ℂ} (h : CD g ψ) {c : OMA.S_mo_146057.Space n} (hc : g c = 1) {τ : ℝ} (hτ : 0 < τ) (ξ : OMA.S_mo_146057.Space n) :
    ‖(∫ η, ψ η * OMA.S_mo_146057.oscillation c η * (PP n τ ‖ξ - η‖ : ℂ)) - (PP n τ ‖ξ‖ : ℂ)‖ₑ ≤ RR (fun x => ‖ψ x‖) τ ξ := by
  have hen : ∀ (z : ℂ) (r : ℝ) (η : OMA.S_mo_146057.Space n), ‖z * OMA.S_mo_146057.oscillation c η * (r:ℂ)‖ₑ = ENNReal.ofReal (‖z‖ * |r|) := by
    intro z r η
    rw [← ofReal_norm_eq_enorm]
    simp only [norm_mul, osc_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hi1 : Integrable (fun η => ψ η * OMA.S_mo_146057.oscillation c η) := by
    refine h.psi.norm.mono' ?_ (Eventually.of_forall fun η => by simp [osc_norm])
    have o1 := osc_cont' (n := n) (X := OMA.S_mo_146057.Space n) (f := fun _ => c) (g := fun η => η) (by fun_prop) (by fun_prop)
    have := h.psc
    exact (by fun_prop : Continuous fun η => ψ η * OMA.S_mo_146057.oscillation c η).aestronglyMeasurable
  have hi2 : Integrable (fun η => ψ η * OMA.S_mo_146057.oscillation c η * (PP n τ ‖ξ - η‖ : ℂ)) := by
    refine (h.psi.norm.mul_const ((π / τ) ^ ((n:ℝ) / 2))).mono' ?_ (Eventually.of_forall fun η => ?_)
    · refine hi1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      unfold PP; fun_prop
    · simp only [norm_mul, osc_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (PP_nonneg hτ)]
      gcongr
      exact PP_le hτ
  unfold RR
  split_ifs with h1
  · have e1 : (PP n τ ‖ξ‖ : ℂ) = ∫ η, ψ η * OMA.S_mo_146057.oscillation c η * (PP n τ ‖ξ‖ : ℂ) := by
      rw [integral_mul_const, ← h.inv c, hc, one_mul]
    rw [e1, ← integral_sub hi2 (hi1.mul_const _)]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
    apply lintegral_congr; intro η
    rw [← mul_sub, ← Complex.ofReal_sub, hen]
  · refine (enorm_sub_le).trans (add_le_add ?_ ?_)
    · refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
      apply lintegral_congr; intro η
      rw [hen, abs_of_nonneg (PP_nonneg hτ)]
    · rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (PP_nonneg hτ)]

lemma diff_ptwise {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hsn : s < (n:ℝ) / 2) {g ψ : OMA.S_mo_146057.Space n → ℂ} (h : CD g ψ)
    {c : OMA.S_mo_146057.Space n} (hc : g c = 1) {ε : ℝ} (hε : 0 < ε) {ξ : OMA.S_mo_146057.Space n} (hξ : ξ ≠ 0) :
    ‖(wt s ξ : ℂ) * ((∫ x, (g x * (bub s ε c x : ℂ)) * OMA.S_mo_146057.oscillation (-x) ξ) - OMA.S_mo_146057.oscillation (-c) ξ * (FF n s ε ξ : ℂ))‖ₑ ≤
      ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal (Ag ((n:ℝ) / 2 - s) ε τ) *
        (ENNReal.ofReal (wt s ξ) * RR (fun x => ‖ψ x‖) τ ξ) := by
  have ha : 0 < (n:ℝ) / 2 - s := by linarith
  obtain ⟨hb1, hb2⟩ := fourier_bubble ha hε h.gi h.gc c ξ
  have hPi := integrable_AgPP hn ha hε (norm_pos_iff.2 hξ)
  have hPi2 : IntegrableOn (fun τ => OMA.S_mo_146057.oscillation (-c) ξ * ((Ag ((n:ℝ) / 2 - s) ε τ * PP n τ ‖ξ‖ : ℝ) : ℂ)) (Ioi 0) :=
    (hPi.ofReal).const_mul _
  have e1 : OMA.S_mo_146057.oscillation (-c) ξ * (FF n s ε ξ : ℂ) =
      ∫ τ in Ioi (0:ℝ), OMA.S_mo_146057.oscillation (-c) ξ * ((Ag ((n:ℝ) / 2 - s) ε τ * PP n τ ‖ξ‖ : ℝ) : ℂ) := by
    rw [integral_const_mul, FF, integral_complex_ofReal]
  unfold bub
  rw [hb2, e1, ← integral_sub hb1 hPi2, ← integral_const_mul]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  have hτ' : (0:ℝ) < τ := hτ
  have hA := Ag_nonneg ha hε hτ'
  rw [conv_formula h.psi h.psc h.inv hτ' c ξ]
  have e2 : (wt s ξ : ℂ) * ((Ag ((n:ℝ) / 2 - s) ε τ : ℂ) * (OMA.S_mo_146057.oscillation (-c) ξ * ∫ η, ψ η * OMA.S_mo_146057.oscillation c η * (PP n τ ‖ξ - η‖ : ℂ)) -
      OMA.S_mo_146057.oscillation (-c) ξ * ((Ag ((n:ℝ) / 2 - s) ε τ * PP n τ ‖ξ‖ : ℝ) : ℂ)) =
      OMA.S_mo_146057.oscillation (-c) ξ * ((Ag ((n:ℝ) / 2 - s) ε τ : ℂ) * ((wt s ξ : ℂ) *
        ((∫ η, ψ η * OMA.S_mo_146057.oscillation c η * (PP n τ ‖ξ - η‖ : ℂ)) - (PP n τ ‖ξ‖ : ℂ)))) := by
    push_cast; ring
  rw [e2, enorm_mul, enorm_mul, enorm_mul, ← ofReal_norm_eq_enorm, osc_norm, ENNReal.ofReal_one, one_mul,
    ← ofReal_norm_eq_enorm (Ag _ _ _ : ℂ), Complex.norm_real, Real.norm_of_nonneg hA,
    ← ofReal_norm_eq_enorm (wt s ξ : ℂ), Complex.norm_real, Real.norm_of_nonneg (wt_nonneg s ξ)]
  gcongr
  exact T_bound h hc hτ' ξ

lemma diff_N2 {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) {g ψ : OMA.S_mo_146057.Space n → ℂ} (h : CD g ψ) :
    ∃ K κ : ℝ, 0 ≤ K ∧ 0 < κ ∧ ∀ (c : OMA.S_mo_146057.Space n) (ε : ℝ), g c = 1 → 0 < ε →
      N2 volume (fun ξ => ‖(wt s ξ : ℂ) * ((∫ x, (g x * (bub s ε c x : ℂ)) * OMA.S_mo_146057.oscillation (-x) ξ) -
        OMA.S_mo_146057.oscillation (-c) ξ * (FF n s ε ξ : ℂ))‖ₑ) ≤ ENNReal.ofReal (K * ε ^ κ) := by
  have ha : 0 < (n:ℝ) / 2 - s := by linarith
  have hG := Real.Gamma_pos_of_pos ha
  obtain ⟨D, κ, hD, hκ, hκ2, hN⟩ := N_all hn hs hsn h.rd
  have hb : 0 < (n:ℝ) / 4 - s / 2 - κ := by linarith
  have hG2 := Real.Gamma_pos_of_pos hb
  refine ⟨D * (Real.Gamma ((n:ℝ) / 2 - s))⁻¹ * Real.Gamma ((n:ℝ) / 4 - s / 2 - κ), 2 * κ, by positivity,
    by positivity, ?_⟩
  intro c ε hc hε
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : ∀ᵐ ξ : OMA.S_mo_146057.Space n, ξ ≠ 0 := Measure.ae_ne volume 0
  have hm : Measurable (Function.uncurry fun (ξ : OMA.S_mo_146057.Space n) (τ : ℝ) =>
      ENNReal.ofReal (Ag ((n:ℝ) / 2 - s) ε τ) * (ENNReal.ofReal (wt s ξ) * RR (fun x => ‖ψ x‖) τ ξ)) := by
    have h1 := (measurable_RR h.rd).comp measurable_swap
    have h2 : Measurable (fun p : OMA.S_mo_146057.Space n × ℝ => ENNReal.ofReal (Ag ((n:ℝ) / 2 - s) ε p.2)) := by
      unfold Ag; fun_prop
    have h3 : Measurable (fun p : OMA.S_mo_146057.Space n × ℝ => ENNReal.ofReal (wt s p.1)) := by
      unfold wt; fun_prop
    exact h2.mul (h3.mul h1)
  calc _ ≤ N2 volume (fun ξ => ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal (Ag ((n:ℝ) / 2 - s) ε τ) *
        (ENNReal.ofReal (wt s ξ) * RR (fun x => ‖ψ x‖) τ ξ)) := by
        apply N2_mono_ae
        filter_upwards [hne] with ξ hξ
        exact diff_ptwise hn hsn h hc hε hξ
    _ ≤ ∫⁻ τ in Ioi (0:ℝ), N2 volume (fun ξ => ENNReal.ofReal (Ag ((n:ℝ) / 2 - s) ε τ) *
        (ENNReal.ofReal (wt s ξ) * RR (fun x => ‖ψ x‖) τ ξ)) := N2_lintegral_le hm
    _ ≤ ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal (D * (Real.Gamma ((n:ℝ) / 2 - s))⁻¹ * ε ^ ((n:ℝ) / 2 - s)) *
          ENNReal.ofReal (τ ^ ((n:ℝ) / 4 - s / 2 - κ - 1) * rexp (-(ε ^ 2 * τ))) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
        have hτ' : (0:ℝ) < τ := hτ
        have hA := Ag_nonneg ha hε hτ'
        rw [N2_const_mul ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right (hN τ hτ') _).trans (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold Ag
        have e1 : τ ^ ((n:ℝ) / 4 - s / 2 - κ - 1) = τ ^ ((n:ℝ) / 2 - s - 1) * τ ^ (s / 2 - (n:ℝ) / 4 - κ) := by
          rw [← Real.rpow_add hτ']; congr 1; ring
        rw [e1]; ring
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_gamma hb (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have e2 : ε ^ ((n:ℝ) / 2 - s) * (1 / ε ^ 2) ^ ((n:ℝ) / 4 - s / 2 - κ) = ε ^ (2 * κ) := by
          rw [one_div, ← Real.rpow_natCast ε 2, ← Real.rpow_neg hε.le, ← Real.rpow_mul hε.le, ← Real.rpow_add hε]
          congr 1; push_cast; ring
        rw [← e2]; ring

/-! ### Part PH -/


lemma FF_scale {n : ℕ} {s ε : ℝ} (hε : 0 < ε) (ξ : OMA.S_mo_146057.Space n) :
    wt s ξ * FF n s ε ξ = ε ^ ((n:ℝ) / 2) * (wt s (ε • ξ) * FF n s 1 (ε • ξ)) := by
  have hnorm : ‖ε • ξ‖ = ε * ‖ξ‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
  have h1 : FF n s ε ξ = ε ^ ((n:ℝ) - ((n:ℝ) / 2 - s)) * FF n s 1 (ε • ξ) := by
    have h := integral_comp_mul_left_Ioi (fun τ => Ag ((n:ℝ) / 2 - s) 1 τ * PP n τ ‖ε • ξ‖) 0
      (show 0 < ε ^ 2 by positivity)
    rw [mul_zero, smul_eq_mul] at h
    have h2 : FF n s 1 (ε • ξ) = ε ^ 2 * ∫ τ in Ioi (0:ℝ), Ag ((n:ℝ) / 2 - s) 1 (ε ^ 2 * τ) * PP n (ε ^ 2 * τ) ‖ε • ξ‖ := by
      rw [h, FF]; field_simp
    rw [h2, FF, ← mul_assoc, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro τ hτ
    have hτ' : (0:ℝ) < τ := hτ
    simp only
    unfold Ag PP
    rw [hnorm]
    have e1 : π ^ 2 / (ε ^ 2 * τ) * (ε * ‖ξ‖) ^ 2 = π ^ 2 / τ * ‖ξ‖ ^ 2 := by field_simp
    have e2 : (π / (ε ^ 2 * τ)) ^ ((n:ℝ) / 2) = ε ^ (-(n:ℝ)) * (π / τ) ^ ((n:ℝ) / 2) := by
      have : π / (ε ^ 2 * τ) = (ε ^ 2)⁻¹ * (π / τ) := by field_simp
      rw [this, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ε 2, ← Real.rpow_neg hε.le,
        ← Real.rpow_mul hε.le]
      congr 2; push_cast; ring
    have e3 : (ε ^ 2 * τ) ^ ((n:ℝ) / 2 - s - 1) = ε ^ (2 * ((n:ℝ) / 2 - s - 1)) * τ ^ ((n:ℝ) / 2 - s - 1) := by
      rw [Real.mul_rpow (by positivity) hτ'.le, ← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      norm_num
    have e4 : ε ^ ((n:ℝ) - ((n:ℝ) / 2 - s)) * ε ^ 2 * (ε ^ (2 * ((n:ℝ) / 2 - s - 1)) * ε ^ (-(n:ℝ))) = ε ^ ((n:ℝ) / 2 - s) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε, ← Real.rpow_add hε, ← Real.rpow_add hε]
      congr 1; push_cast; ring
    rw [e1, e2, e3, ← e4]
    simp only [Real.one_rpow, one_pow, one_mul]
    ring
  have h2 : wt s (ε • ξ) = ε ^ s * wt s ξ := by
    unfold wt
    rw [hnorm, ← Real.mul_rpow hε.le (by positivity)]; congr 1; ring
  have h3 : ε ^ ((n:ℝ) - ((n:ℝ) / 2 - s)) = ε ^ ((n:ℝ) / 2) * ε ^ s := by
    rw [← Real.rpow_add hε]; congr 1; ring
  rw [h1, h2, h3]; ring

/-- limit profile in frequency space -/
noncomputable def ff (n : ℕ) (s : ℝ) (ξ : OMA.S_mo_146057.Space n) : ℝ := wt s ξ * FF n s 1 ξ

lemma FF_nonneg {n : ℕ} {s : ℝ} (hsn : s < (n:ℝ) / 2) (ξ : OMA.S_mo_146057.Space n) : 0 ≤ FF n s 1 ξ := by
  unfold FF
  apply setIntegral_nonneg measurableSet_Ioi
  intro τ hτ
  exact mul_nonneg (Ag_nonneg (by linarith) one_pos hτ) (PP_nonneg hτ)

lemma ff_nonneg {n : ℕ} {s : ℝ} (hsn : s < (n:ℝ) / 2) (ξ : OMA.S_mo_146057.Space n) : 0 ≤ ff n s ξ :=
  mul_nonneg (wt_nonneg _ _) (FF_nonneg hsn ξ)

lemma measurable_ff {n : ℕ} {s : ℝ} : Measurable (ff n s) := by
  unfold ff
  refine (measurable_wt s).mul ?_
  have h : Measurable (Function.uncurry fun (ξ : OMA.S_mo_146057.Space n) (τ : ℝ) => Ag ((n:ℝ) / 2 - s) 1 τ * PP n τ ‖ξ‖) := by
    unfold Function.uncurry Ag PP; fun_prop
  exact (h.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioi (0:ℝ)))).measurable

lemma ff_lint {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hsn : s < (n:ℝ) / 2) :
    ∀ᵐ ξ : OMA.S_mo_146057.Space n, ENNReal.ofReal (ff n s ξ) =
      ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal (wt s ξ * (Ag ((n:ℝ) / 2 - s) 1 τ * PP n τ ‖ξ‖)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hne : ∀ᵐ ξ : OMA.S_mo_146057.Space n, ξ ≠ 0 := Measure.ae_ne volume 0
  filter_upwards [hne] with ξ hξ
  have hi := integrable_AgPP hn (show 0 < (n:ℝ) / 2 - s by linarith) one_pos (norm_pos_iff.2 hξ)
  rw [ff, FF, ← integral_const_mul]
  apply ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact mul_nonneg (wt_nonneg _ _) (mul_nonneg (Ag_nonneg (by linarith) one_pos hτ) (PP_nonneg hτ))

lemma ff_energy {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) :
    ∫⁻ ξ : OMA.S_mo_146057.Space n, ENNReal.ofReal (ff n s ξ) ^ 2 = ENNReal.ofReal (En n s) := by
  rw [← energy_lint hn hs hsn]
  apply lintegral_congr_ae
  filter_upwards [ff_lint hn hsn] with ξ hξ
  rw [hξ]

lemma ff_int {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) :
    Integrable (ff n s) := by
  have ha : 0 < (n:ℝ) / 2 - s := by linarith
  have hG := Real.Gamma_pos_of_pos ha
  have hM := Mom_pos hn hs.le
  refine ⟨measurable_ff.aestronglyMeasurable, ?_⟩
  have h0 : ∀ ξ : OMA.S_mo_146057.Space n, ‖ff n s ξ‖ₑ = ENNReal.ofReal (ff n s ξ) := fun ξ => Real.enorm_of_nonneg (ff_nonneg hsn ξ)
  unfold HasFiniteIntegral
  simp only [h0]
  rw [lintegral_congr_ae (ff_lint hn hsn), lintegral_lintegral_swap (measurable_kernel s _ _).aemeasurable]
  have h1 : ∀ τ ∈ Ioi (0:ℝ), ∫⁻ ξ : OMA.S_mo_146057.Space n, ENNReal.ofReal (wt s ξ * (Ag ((n:ℝ) / 2 - s) 1 τ * PP n τ ‖ξ‖)) =
      ENNReal.ofReal ((Real.Gamma ((n:ℝ) / 2 - s))⁻¹ * (2 * π) ^ s * π ^ ((n:ℝ) / 2) * Mom n s * (π ^ 2) ^ (-((n:ℝ) + s) / 2)) *
        ENNReal.ofReal (τ ^ (((n:ℝ) / 2 - s / 2) - 1) * rexp (-(1 * τ))) := by
    intro τ hτ
    have hτ' : (0:ℝ) < τ := hτ
    have h2 : ∀ ξ : OMA.S_mo_146057.Space n, ENNReal.ofReal (wt s ξ * (Ag ((n:ℝ) / 2 - s) 1 τ * PP n τ ‖ξ‖)) =
        ENNReal.ofReal ((2 * π) ^ s * Ag ((n:ℝ) / 2 - s) 1 τ * (π / τ) ^ ((n:ℝ) / 2)) *
          ENNReal.ofReal (‖ξ‖ ^ s * rexp (-(π ^ 2 / τ * ‖ξ‖ ^ 2))) := by
      intro ξ
      have hA := Ag_nonneg ha one_pos hτ'
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold wt PP
      rw [Real.mul_rpow (by positivity) (by positivity)]; ring
    simp only [h2]
    have hA := Ag_nonneg ha one_pos hτ'
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_moment hn hs.le (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e1 : (π ^ 2 / τ) ^ (-((n:ℝ) + s) / 2) = (π ^ 2) ^ (-((n:ℝ) + s) / 2) * τ ^ (((n:ℝ) + s) / 2) := by
      rw [Real.div_rpow (by positivity) hτ'.le, div_eq_mul_inv, ← Real.rpow_neg hτ'.le]
      congr 2; ring
    have e2 : (π / τ) ^ ((n:ℝ) / 2) = π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2)) := by
      rw [Real.div_rpow pi_pos.le hτ'.le, div_eq_mul_inv, ← Real.rpow_neg hτ'.le]
    have e3 : τ ^ ((n:ℝ) / 2 - s / 2 - 1) = τ ^ ((n:ℝ) / 2 - s - 1) * τ ^ (-((n:ℝ) / 2)) * τ ^ (((n:ℝ) + s) / 2) := by
      rw [← Real.rpow_add hτ', ← Real.rpow_add hτ']; congr 1; ring
    rw [e1, e2, e3]
    unfold Ag
    simp only [Real.one_rpow, one_pow, one_mul]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lint_gamma (by linarith) one_pos]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma En_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) : 0 < En n s := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 - s by linarith)
  have h2 := Real.Gamma_pos_of_pos (show 0 < ((n:ℝ) + 2 * s) / 2 by positivity)
  have h3 := Real.Gamma_pos_of_pos hn'
  have h4 := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 by positivity)
  unfold En Nq; positivity

lemma ff_mem2 {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) :
    MemLp (ff n s) 2 volume := by
  refine ⟨measurable_ff.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have h0 : ∀ ξ : OMA.S_mo_146057.Space n, ‖ff n s ξ‖ₑ = ENNReal.ofReal (ff n s ξ) := fun ξ => Real.enorm_of_nonneg (ff_nonneg hsn ξ)
  simp only [h0]
  have := ff_energy hn hs hsn
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  rw [this]; exact ENNReal.ofReal_lt_top

/-! ### Part PI -/


/-- bubble with exponent chosen for the critical norm -/
lemma lint_japanese {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ z : OMA.S_mo_146057.Space n, ENNReal.ofReal ((1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ)) = ENNReal.ofReal (Nq n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG := Real.Gamma_pos_of_pos hn'
  have h1 : ∀ z : OMA.S_mo_146057.Space n, ENNReal.ofReal ((1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ)) =
      ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal (Ag n 1 τ * rexp (-(τ * ‖z‖ ^ 2))) := by
    intro z
    have h := schwinger hn' one_pos (y := ‖z‖)
    simp only [one_pow] at h
    symm
    rw [h]
    refine (lint_of_integral ?_ ?_ rfl)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      exact mul_nonneg (Ag_nonneg hn' one_pos hτ) (Real.exp_pos _).le
    · rw [← h]; positivity
  simp only [h1]
  rw [lintegral_lintegral_swap]
  swap
  · apply Measurable.aemeasurable
    unfold Function.uncurry Ag; fun_prop
  have h2 : ∀ τ ∈ Ioi (0:ℝ), ∫⁻ z : OMA.S_mo_146057.Space n, ENNReal.ofReal (Ag n 1 τ * rexp (-(τ * ‖z‖ ^ 2))) =
      ENNReal.ofReal ((Real.Gamma (n:ℝ))⁻¹ * π ^ ((n:ℝ) / 2)) * ENNReal.ofReal (τ ^ ((n:ℝ) / 2 - 1) * rexp (-(1 * τ))) := by
    intro τ hτ
    have hτ' : (0:ℝ) < τ := hτ
    have hA := Ag_nonneg hn' one_pos hτ'
    simp only [ENNReal.ofReal_mul hA]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lint_gauss hτ', ← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e2 : (π / τ) ^ ((n:ℝ) / 2) = π ^ ((n:ℝ) / 2) * τ ^ (-((n:ℝ) / 2)) := by
      rw [Real.div_rpow pi_pos.le hτ'.le, div_eq_mul_inv, ← Real.rpow_neg hτ'.le]
    have e3 : τ ^ ((n:ℝ) / 2 - 1) = τ ^ ((n:ℝ) - 1) * τ ^ (-((n:ℝ) / 2)) := by
      rw [← Real.rpow_add hτ']; congr 1; ring
    rw [e2, e3]; unfold Ag
    simp only [Real.one_rpow, one_pow, one_mul]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lint_gamma (by positivity) one_pos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold Nq
  simp only [div_one, Real.one_rpow, one_mul]
  field_simp

lemma Nq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < Nq n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h3 := Real.Gamma_pos_of_pos hn'
  have h4 := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 by positivity)
  unfold Nq; positivity

lemma japanese {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun z : OMA.S_mo_146057.Space n => (1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ)) ∧
      ∫ z : OMA.S_mo_146057.Space n, (1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ) = Nq n := by
  have h := lint_japanese hn
  have hnn : ∀ z : OMA.S_mo_146057.Space n, 0 ≤ (1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ) := fun z => by positivity
  have hm : AEStronglyMeasurable (fun z : OMA.S_mo_146057.Space n => (1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ)) volume := by
    apply Measurable.aestronglyMeasurable; fun_prop
  constructor
  · refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), h]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hm, h, ENNReal.toReal_ofReal (Nq_pos hn).le]

/-- convergence of the critical norm integral -/
lemma crit_tendsto {n : ℕ} (hn : 1 ≤ n) {χ : OMA.S_mo_146057.Space n → ℝ} (hc : Continuous χ) (hcs : HasCompactSupport χ)
    {σ : OMA.S_mo_146057.Space n} (h1 : χ σ = 1) {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ => ∫ x, |χ x| ^ q * ((1 - t) / ((1 - t) ^ 2 + ‖x - t • σ‖ ^ 2)) ^ (n:ℝ))
      (𝓝[Iio 1] (1:ℝ)) (𝓝 (Nq n)) := by
  obtain ⟨hJi, hJ⟩ := japanese hn
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM σ)
  have hsub : ∀ t ∈ Iio (1:ℝ), ∫ x, |χ x| ^ q * ((1 - t) / ((1 - t) ^ 2 + ‖x - t • σ‖ ^ 2)) ^ (n:ℝ) =
      ∫ z : OMA.S_mo_146057.Space n, |χ (t • σ + (1 - t) • z)| ^ q * (1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ) := by
    intro t ht
    have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
    set F : OMA.S_mo_146057.Space n → ℝ := fun x => |χ x| ^ q * ((1 - t) / ((1 - t) ^ 2 + ‖x - t • σ‖ ^ 2)) ^ (n:ℝ) with hF
    have e1 := Measure.integral_comp_smul (volume : Measure (OMA.S_mo_146057.Space n)) (fun x => F (t • σ + x)) (1 - t)
    rw [integral_add_left_eq_self F (t • σ)] at e1
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at e1
    have e2 : ∫ x, F x = (1 - t) ^ n * ∫ z : OMA.S_mo_146057.Space n, F (t • σ + (1 - t) • z) := by
      rw [e1, abs_of_pos (by positivity)]; field_simp
    rw [e2, ← integral_const_mul]
    apply integral_congr_ae; refine Eventually.of_forall fun z => ?_
    simp only [hF, add_sub_cancel_left]
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    have e3 : (1 - t) / ((1 - t) ^ 2 + ((1 - t) * ‖z‖) ^ 2) = (1 - t)⁻¹ * (1 / (1 + ‖z‖ ^ 2)) := by
      field_simp
    rw [e3, Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast (1 - t)⁻¹ n, inv_pow]
    field_simp
  have hev : ∀ᶠ t in 𝓝[Iio 1] (1:ℝ), ∫ z : OMA.S_mo_146057.Space n, |χ (t • σ + (1 - t) • z)| ^ q * (1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ) =
      ∫ x, |χ x| ^ q * ((1 - t) / ((1 - t) ^ 2 + ‖x - t • σ‖ ^ 2)) ^ (n:ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hsub t ht).symm
  refine Tendsto.congr' hev ?_
  rw [← hJ]
  refine tendsto_integral_filter_of_dominated_convergence (fun z : OMA.S_mo_146057.Space n => M ^ q * (1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ)) ?_ ?_
    (hJi.const_mul _) ?_
  · refine Eventually.of_forall fun t => ?_
    apply Measurable.aestronglyMeasurable
    have := hc.measurable
    fun_prop
  · refine Eventually.of_forall fun t => Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    exact hM _
  · refine Eventually.of_forall fun z => ?_
    have hcont : ContinuousAt (fun t : ℝ => |χ (t • σ + (1 - t) • z)| ^ q * (1 / (1 + ‖z‖ ^ 2)) ^ (n:ℝ)) 1 := by
      have : Continuous (fun t : ℝ => |χ (t • σ + (1 - t) • z)| ^ q) :=
        (by fun_prop : Continuous fun t : ℝ => |χ (t • σ + (1 - t) • z)|).rpow_const fun _ => Or.inr hq.le
      exact (this.mul continuous_const).continuousAt
    have h2 := hcont.tendsto
    simp only [one_smul, sub_self, zero_smul, add_zero, h1, abs_one, Real.one_rpow, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds

/-! ### Part PJ -/


lemma osc_symm {n : ℕ} (x y : OMA.S_mo_146057.Space n) : OMA.S_mo_146057.oscillation (-y) (-x) = OMA.S_mo_146057.oscillation x y := by
  unfold OMA.S_mo_146057.oscillation
  rw [inner_neg_neg, real_inner_comm]

/-- inverse Fourier integral -/
noncomputable def Finv {n : ℕ} (F : OMA.S_mo_146057.Space n → ℂ) (x : OMA.S_mo_146057.Space n) : ℂ := ∫ ξ, OMA.S_mo_146057.oscillation x ξ * F ξ

lemma Finv_eq {n : ℕ} (F : OMA.S_mo_146057.Space n → ℂ) (x : OMA.S_mo_146057.Space n) : Finv F x = FourierTransform.fourier F (-x) := by
  rw [fourier_osc, Finv]
  apply integral_congr_ae; refine Eventually.of_forall fun y => ?_
  simp only
  rw [osc_symm, mul_comm]

lemma Finv_cont {n : ℕ} {F : OMA.S_mo_146057.Space n → ℂ} (hF : Integrable F) : Continuous (Finv F) := by
  have h : Continuous (FourierTransform.fourier F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hF
  have h2 : Finv F = fun x => FourierTransform.fourier F (-x) := funext (Finv_eq F)
  rw [h2]; fun_prop

lemma lint_sq_eq {n : ℕ} {f : OMA.S_mo_146057.Space n → ℂ} (h : MemLp f 2 volume) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
  have hi : Integrable (fun x => ‖f x‖ ^ 2) := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  apply lintegral_congr; intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma Finv_lint {n : ℕ} {F : OMA.S_mo_146057.Space n → ℂ} (h1 : Integrable F) (h2 : MemLp F 2 volume) :
    ∫⁻ x, ‖Finv F x‖ₑ ^ 2 = ∫⁻ ξ, ‖F ξ‖ₑ ^ 2 := by
  obtain ⟨hm, _, he⟩ := MO218508H3.plancherel_L1_L2 h1 h2
  simp only [Finv_eq]
  rw [lintegral_neg_eq_self (fun x => ‖FourierTransform.fourier F x‖ₑ ^ 2), lint_sq_eq hm, lint_sq_eq h2, he]

lemma Finv_N2 {n : ℕ} {F : OMA.S_mo_146057.Space n → ℂ} (h1 : Integrable F) (h2 : MemLp F 2 volume) :
    N2 volume (fun x => ‖Finv F x‖ₑ) = N2 volume (fun ξ => ‖F ξ‖ₑ) := by
  unfold N2; rw [Finv_lint h1 h2]

lemma Finv_sub {n : ℕ} {F G : OMA.S_mo_146057.Space n → ℂ} (h1 : Integrable F) (h2 : Integrable G) (x : OMA.S_mo_146057.Space n) :
    Finv (fun ξ => F ξ - G ξ) x = Finv F x - Finv G x := by
  have key : ∀ {F : OMA.S_mo_146057.Space n → ℂ}, Integrable F → Integrable (fun ξ => OMA.S_mo_146057.oscillation x ξ * F ξ) := by
    intro F hF
    refine hF.norm.mono' ?_ (Eventually.of_forall fun η => by simp [osc_norm])
    have o1 := osc_cont' (n := n) (X := OMA.S_mo_146057.Space n) (f := fun _ => x) (g := fun η => η) (by fun_prop) (by fun_prop)
    exact o1.aestronglyMeasurable.mul hF.aestronglyMeasurable
  unfold Finv
  rw [← integral_sub (key h1) (key h2)]
  apply integral_congr_ae; refine Eventually.of_forall fun ξ => ?_
  simp only; ring

/-- spectral side of the translated bubble -/
noncomputable def GG (n : ℕ) (s ε : ℝ) (c ξ : OMA.S_mo_146057.Space n) : ℂ := (wt s ξ : ℂ) * (OMA.S_mo_146057.oscillation (-c) ξ * (FF n s ε ξ : ℂ))

lemma GG_eq {n : ℕ} {s ε : ℝ} (hε : 0 < ε) (c ξ : OMA.S_mo_146057.Space n) :
    GG n s ε c ξ = (ε ^ ((n:ℝ) / 2) : ℝ) * (OMA.S_mo_146057.oscillation (-c) ξ * (ff n s (ε • ξ) : ℂ)) := by
  have h := FF_scale (n := n) (s := s) hε ξ
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  unfold GG ff
  push_cast at h' ⊢
  linear_combination (OMA.S_mo_146057.oscillation (-c) ξ) * h'

lemma ffC_int {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) :
    Integrable (fun ξ : OMA.S_mo_146057.Space n => (ff n s ξ : ℂ)) := (ff_int hn hs hsn).ofReal

lemma ffC_mem {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) :
    MemLp (fun ξ : OMA.S_mo_146057.Space n => (ff n s ξ : ℂ)) 2 volume := (ff_mem2 hn hs hsn).ofReal

lemma lint_affine {n : ℕ} {ε : ℝ} (hε : 0 < ε) (c : OMA.S_mo_146057.Space n) {f : OMA.S_mo_146057.Space n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x = ENNReal.ofReal (ε ^ n) * ∫⁻ z, f (c + ε • z) := by
  have h1 : ∫⁻ z, f (c + ε • z) = ∫⁻ y, f (c + y) ∂(Measure.map (fun z : OMA.S_mo_146057.Space n => ε • z) volume) := by
    rw [lintegral_map (by fun_prop) (by fun_prop)]
  rw [h1, Measure.map_addHaar_smul volume hε.ne', lintegral_smul_measure, lintegral_add_left_eq_self f c,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  rw [abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

lemma GG_int {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) {ε : ℝ} (hε : 0 < ε) (c : OMA.S_mo_146057.Space n) :
    Integrable (GG n s ε c) := by
  have h : GG n s ε c = fun ξ => ((ε ^ ((n:ℝ) / 2) : ℝ) : ℂ) * (OMA.S_mo_146057.oscillation (-c) ξ * (ff n s (ε • ξ) : ℂ)) :=
    funext (GG_eq hε c)
  rw [h]
  apply Integrable.const_mul
  have h1 : Integrable (fun ξ : OMA.S_mo_146057.Space n => (ff n s (ε • ξ) : ℂ)) := (ffC_int hn hs hsn).comp_smul hε.ne'
  refine h1.norm.mono' ?_ (Eventually.of_forall fun η => by simp [osc_norm])
  have o1 := osc_cont' (n := n) (X := OMA.S_mo_146057.Space n) (f := fun _ => -c) (g := fun η => η) (by fun_prop) (by fun_prop)
  exact o1.aestronglyMeasurable.mul h1.aestronglyMeasurable

lemma GG_lint {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) {ε : ℝ} (hε : 0 < ε) (c : OMA.S_mo_146057.Space n) :
    ∫⁻ ξ, ‖GG n s ε c ξ‖ₑ ^ 2 = ENNReal.ofReal (En n s) := by
  rw [← ff_energy hn hs hsn]
  have hm := measurable_ff (n := n) (s := s)
  rw [lint_affine hε 0 (f := fun ξ : OMA.S_mo_146057.Space n => ENNReal.ofReal (ff n s ξ) ^ 2) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro ξ
  rw [GG_eq hε, zero_add, enorm_mul, enorm_mul, ← ofReal_norm (OMA.S_mo_146057.oscillation (-c) ξ), osc_norm, ENNReal.ofReal_one, one_mul,
    ← ofReal_norm (ff n s (ε • ξ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (ff_nonneg hsn _),
    ← ofReal_norm ((ε ^ ((n:ℝ) / 2) : ℝ) : ℂ), Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  congr 1
  rw [← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [← Real.rpow_natCast (ε ^ ((n:ℝ) / 2)) 2, ← Real.rpow_mul hε.le, ← Real.rpow_natCast ε n]
  congr 1; push_cast; ring

lemma mem2_of_lint {n : ℕ} {F : OMA.S_mo_146057.Space n → ℂ} (h : AEStronglyMeasurable F volume) (h2 : ∫⁻ ξ, ‖F ξ‖ₑ ^ 2 ≠ ∞) :
    MemLp F 2 volume := by
  refine ⟨h, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
  exact h2.lt_top

lemma GG_mem {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) {ε : ℝ} (hε : 0 < ε) (c : OMA.S_mo_146057.Space n) :
    MemLp (GG n s ε c) 2 volume := by
  refine mem2_of_lint (GG_int hn hs hsn hε c).aestronglyMeasurable ?_
  rw [GG_lint hn hs hsn hε c]; exact ENNReal.ofReal_ne_top

/-- limit profile in physical space -/
noncomputable def V0 (n : ℕ) (s : ℝ) : OMA.S_mo_146057.Space n → ℂ := Finv (fun ξ : OMA.S_mo_146057.Space n => (ff n s ξ : ℂ))

lemma V_scale {n : ℕ} {s : ℝ} {ε : ℝ} (hε : 0 < ε) (c z : OMA.S_mo_146057.Space n) :
    ‖Finv (GG n s ε c) (c + ε • z)‖ₑ ^ 2 * ENNReal.ofReal (ε ^ n) = ‖V0 n s z‖ₑ ^ 2 := by
  have h1 : Finv (GG n s ε c) (c + ε • z) = ((ε ^ ((n:ℝ) / 2) : ℝ) : ℂ) * (((ε ^ n)⁻¹ : ℝ) * V0 n s z) := by
    unfold V0 Finv
    have h2 := Measure.integral_comp_smul (volume : Measure (OMA.S_mo_146057.Space n)) (fun ξ => OMA.S_mo_146057.oscillation z ξ * (ff n s ξ : ℂ)) ε
    simp only [finrank_euclideanSpace, Fintype.card_fin] at h2
    rw [abs_of_pos (by positivity), Complex.real_smul] at h2
    rw [← h2, ← integral_const_mul]
    apply integral_congr_ae; refine Eventually.of_forall fun ξ => ?_
    simp only
    rw [GG_eq hε, osc_add]
    have h3 : OMA.S_mo_146057.oscillation (ε • z) ξ = OMA.S_mo_146057.oscillation z (ε • ξ) := by
      unfold OMA.S_mo_146057.oscillation
      rw [real_inner_smul_left, real_inner_smul_right]
    rw [h3]
    have h4 := osc_neg_mul c ξ
    linear_combination (((ε ^ ((n:ℝ) / 2) : ℝ) : ℂ) * OMA.S_mo_146057.oscillation z (ε • ξ) * (ff n s (ε • ξ) : ℂ)) * h4
  rw [h1, enorm_mul, enorm_mul, ← ofReal_norm (((ε ^ ((n:ℝ) / 2) : ℝ)) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (by positivity), ← ofReal_norm (((ε ^ n)⁻¹ : ℝ) : ℂ), Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow, mul_pow, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity)]
  calc _ = (ENNReal.ofReal ((ε ^ ((n:ℝ) / 2)) ^ 2) * ENNReal.ofReal ((ε ^ n)⁻¹ ^ 2) * ENNReal.ofReal (ε ^ n)) *
        ‖V0 n s z‖ₑ ^ 2 := by ring
    _ = 1 * ‖V0 n s z‖ₑ ^ 2 := by
        congr 1
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
        congr 1
        rw [← Real.rpow_natCast (ε ^ ((n:ℝ) / 2)) 2, ← Real.rpow_mul hε.le]
        have : (n:ℝ) / 2 * (2:ℕ) = n := by push_cast; ring
        rw [this, Real.rpow_natCast]; field_simp
    _ = _ := one_mul _

lemma V_conc {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) (σ : OMA.S_mo_146057.Space n) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun t : ℝ => ∫⁻ x in {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}, ‖Finv (GG n s (1 - t) (t • σ)) x‖ₑ ^ 2)
      (𝓝[Iio 1] (1:ℝ)) (𝓝 0) := by
  have hA : MeasurableSet {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖} := measurableSet_le measurable_const (by fun_prop)
  have hV0c : Continuous (V0 n s) := Finv_cont (ffC_int hn hs hsn)
  have hV0 : ∫⁻ z, ‖V0 n s z‖ₑ ^ 2 ≠ ∞ := by
    unfold V0
    rw [Finv_lint (ffC_int hn hs hsn) (ffC_mem hn hs hsn), lint_sq_eq (ffC_mem hn hs hsn)]
    exact ENNReal.ofReal_ne_top
  have hsub : ∀ t ∈ Iio (1:ℝ), ∫⁻ x in {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}, ‖Finv (GG n s (1 - t) (t • σ)) x‖ₑ ^ 2 =
      ∫⁻ z, {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}.indicator (fun _ => (1:ℝ≥0∞)) (t • σ + (1 - t) • z) * ‖V0 n s z‖ₑ ^ 2 := by
    intro t ht
    have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
    have hc := (Finv_cont (GG_int hn hs hsn hε (t • σ))).measurable
    rw [← lintegral_indicator hA, lint_affine hε (t • σ) ((by fun_prop : Measurable fun x => ‖Finv (GG n s (1 - t) (t • σ)) x‖ₑ ^ 2).indicator hA),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr; intro z
    rw [← V_scale hε (t • σ) z]
    by_cases hz : (t • σ + (1 - t) • z) ∈ {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}
    · rw [indicator_of_mem hz, indicator_of_mem hz]; ring
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]; ring
  have hev : ∀ᶠ t in 𝓝[Iio 1] (1:ℝ),
      ∫⁻ z, {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}.indicator (fun _ => (1:ℝ≥0∞)) (t • σ + (1 - t) • z) * ‖V0 n s z‖ₑ ^ 2 =
      ∫⁻ x in {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}, ‖Finv (GG n s (1 - t) (t • σ)) x‖ₑ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hsub t ht).symm
  refine Tendsto.congr' hev ?_
  have h0 : ∫⁻ _ : OMA.S_mo_146057.Space n, (0:ℝ≥0∞) = 0 := lintegral_zero
  rw [← h0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun z => ‖V0 n s z‖ₑ ^ 2) ?_ ?_ hV0 ?_
  · refine Eventually.of_forall fun t => ?_
    have h1 : Measurable (fun z : OMA.S_mo_146057.Space n => {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}.indicator (fun _ => (1:ℝ≥0∞)) (t • σ + (1 - t) • z)) :=
      (measurable_const.indicator hA).comp (by fun_prop : Measurable fun z : OMA.S_mo_146057.Space n => t • σ + (1 - t) • z)
    have h2 := hV0c.measurable
    fun_prop
  · refine Eventually.of_forall fun t => Eventually.of_forall fun z => ?_
    refine mul_le_of_le_one_left (by positivity) ?_
    exact indicator_le_self' (fun _ _ => by positivity) _ |>.trans le_rfl
  · refine Eventually.of_forall fun z => ?_
    have hcont : Tendsto (fun t : ℝ => ‖t • σ + (1 - t) • z - σ‖) (𝓝[Iio 1] 1) (𝓝 0) := by
      have : Continuous fun t : ℝ => ‖t • σ + (1 - t) • z - σ‖ := by fun_prop
      have h2 := this.tendsto 1
      simp only [one_smul, sub_self, zero_smul, add_zero, norm_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hcont.eventually_lt_const hη] with t ht
    rw [indicator_of_notMem (by simpa using ht), zero_mul]

/-! ### Part PK -/


lemma concentration {n : ℕ} {Ω : Set (OMA.S_mo_146057.Space n)} {σ : OMA.S_mo_146057.Space n} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hσ : σ ∈ Ω)
    {ρ : ℝ → OMA.S_mo_146057.Space n → ℝ} {l : Filter ℝ} (h0 : ∀ t x, 0 ≤ ρ t x) (hi : ∀ᶠ t in l, Integrable (ρ t))
    {S : ℝ} (hS : 0 < S)
    (hT : Tendsto (fun t => ∫ x, ρ t x) l (𝓝 S))
    (hO : ∀ η : ℝ, 0 < η → Tendsto (fun t => ∫ x in {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}, ρ t x) l (𝓝 0)) :
    Tendsto (fun t => ∫ x in Ω, ρ t x) l (𝓝 S) ∧
    Tendsto (fun t => ∫ x in Ω, ρ t x • x) l (𝓝 (S • σ)) ∧
    Tendsto (fun t => (∫ x in Ω, ρ t x)⁻¹ • ∫ x in Ω, ρ t x • x) l (𝓝 σ) := by
  have hΩm := hΩo.measurableSet
  have hAm : ∀ η : ℝ, MeasurableSet {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖} := fun η => measurableSet_le measurable_const (by fun_prop)
  obtain ⟨η0, hη0, hball⟩ := Metric.isOpen_iff.1 hΩo σ hσ
  have hcompl : Ωᶜ ⊆ {x : OMA.S_mo_146057.Space n | η0 ≤ ‖x - σ‖} := by
    intro x hx
    by_contra hcon
    exact hx (hball (by simpa [Metric.mem_ball, dist_eq_norm] using hcon))
  have hmass : Tendsto (fun t => ∫ x in Ω, ρ t x) l (𝓝 S) := by
    have h1 : Tendsto (fun t => ∫ x in Ωᶜ, ρ t x) l (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hO η0 hη0) ?_ ?_
      · exact Eventually.of_forall fun t => integral_nonneg (h0 t)
      · filter_upwards [hi] with t ht
        exact setIntegral_mono_set ht.integrableOn (Eventually.of_forall (h0 t)) (Eventually.of_forall hcompl)
    have h2 := hT.sub h1
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hi] with t ht
    rw [← integral_add_compl hΩm ht]; ring
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ Ω, ‖x - σ‖ ≤ R := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall σ
    exact ⟨max R 1, by positivity, fun x hx => by
      have := hR hx
      rw [Metric.mem_closedBall, dist_eq_norm] at this
      exact this.trans (le_max_left _ _)⟩
  have hdiff : Tendsto (fun t => ∫ x in Ω, ρ t x • (x - σ)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro δ hδ
    set η : ℝ := δ / (2 * (S + 1)) with hη
    have hη' : 0 < η := by positivity
    have h1 : ∀ᶠ t in l, ∫ x, ρ t x < S + 1 := hT.eventually_lt_const (by linarith)
    have h2 : ∀ᶠ t in l, ∫ x in {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}, ρ t x < δ / (2 * R) :=
      (hO η hη').eventually_lt_const (by positivity)
    filter_upwards [hi, h1, h2] with t ht ht1 ht2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hb : ∀ x ∈ Ω, ‖ρ t x • (x - σ)‖ ≤ η * ρ t x + R * ({x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}.indicator (ρ t) x) := by
      intro x hx
      have h3 := h0 t x
      rw [norm_smul, Real.norm_of_nonneg h3]
      by_cases hxA : x ∈ {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}
      · rw [indicator_of_mem hxA]
        nlinarith [hR x hx, mul_nonneg hη'.le h3, mul_le_mul_of_nonneg_left (hR x hx) h3]
      · rw [indicator_of_notMem hxA]
        have h4 : ‖x - σ‖ < η := by simpa using hxA
        nlinarith [mul_le_mul_of_nonneg_left h4.le h3]
    have hind : Integrable ({x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}.indicator (ρ t)) := ht.indicator (hAm η)
    have hdom : Integrable (fun x => η * ρ t x + R * ({x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}.indicator (ρ t) x)) :=
      (ht.const_mul η).add (hind.const_mul R)
    calc ‖∫ x in Ω, ρ t x • (x - σ)‖ ≤ ∫ x in Ω, (η * ρ t x + R * ({x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}.indicator (ρ t) x)) := by
          refine norm_integral_le_of_norm_le hdom.integrableOn ?_
          filter_upwards [ae_restrict_mem hΩm] with x hx
          exact hb x hx
      _ ≤ ∫ x, (η * ρ t x + R * ({x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}.indicator (ρ t) x)) := by
          refine setIntegral_le_integral hdom (Eventually.of_forall fun x => ?_)
          have h5 : 0 ≤ {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}.indicator (ρ t) x := indicator_nonneg (fun y _ => h0 t y) x
          have h6 := h0 t x
          show (0:ℝ) ≤ _
          positivity
      _ = η * (∫ x, ρ t x) + R * ∫ x in {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}, ρ t x := by
          rw [integral_add (ht.const_mul η) (hind.const_mul R), integral_const_mul, integral_const_mul,
            integral_indicator (hAm η)]
      _ < η * (S + 1) + R * (δ / (2 * R)) := by gcongr
      _ = δ := by rw [hη]; field_simp; ring
  have hmom : Tendsto (fun t => ∫ x in Ω, ρ t x • x) l (𝓝 (S • σ)) := by
    have h1 := hdiff.add (hmass.smul_const σ)
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hi] with t ht
    have hs : IntegrableOn (fun x => ρ t x • σ) Ω := (ht.smul_const σ).integrableOn
    have hd : IntegrableOn (fun x => ρ t x • (x - σ)) Ω := by
      refine (ht.const_mul R).integrableOn.mono' ?_ ?_
      · exact (ht.aestronglyMeasurable.smul (by fun_prop : Continuous fun x : OMA.S_mo_146057.Space n => x - σ).aestronglyMeasurable).restrict
      · filter_upwards [ae_restrict_mem hΩm] with x hx
        rw [norm_smul, Real.norm_of_nonneg (h0 t x), mul_comm]
        exact mul_le_mul_of_nonneg_right (hR x hx) (h0 t x)
    rw [← integral_smul_const, ← integral_add hd hs]
    apply integral_congr_ae; refine Eventually.of_forall fun x => ?_
    simp only [smul_sub, sub_add_cancel]
  refine ⟨hmass, hmom, ?_⟩
  have h1 := (hmass.inv₀ hS.ne').smul hmom
  rwa [smul_smul, inv_mul_cancel₀ hS.ne', one_smul] at h1

/-! ### Part PM -/


lemma cutoff_data {n : ℕ} {χ : OMA.S_mo_146057.Space n → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) χ) (h2 : HasCompactSupport χ) :
    ∃ ψ : OMA.S_mo_146057.Space n → ℂ, CD (fun x => (χ x : ℂ)) ψ := by
  let φ : SchwartzMap (OMA.S_mo_146057.Space n) ℂ := (h2.comp_left (g := fun r : ℝ => (r : ℂ)) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp h1)
  have hφ : ∀ x, φ x = (χ x : ℂ) := fun _ => rfl
  let ψ : SchwartzMap (OMA.S_mo_146057.Space n) ℂ := FourierTransform.fourier φ
  have hψ : (ψ : OMA.S_mo_146057.Space n → ℂ) = FourierTransform.fourier (φ : OMA.S_mo_146057.Space n → ℂ) := SchwartzMap.fourier_coe φ
  refine ⟨ψ, ?_, ?_, ψ.integrable, ψ.continuous, rd_schwartz ψ, ?_⟩
  · exact φ.integrable
  · exact φ.continuous
  · intro x
    rw [← hφ x, ← fourierInv_osc, hψ]
    symm
    refine Integrable.fourierInv_fourier_eq φ.integrable ?_ φ.continuous.continuousAt
    rw [← hψ]; exact ψ.integrable

lemma bub_contDiff {n : ℕ} {s ε : ℝ} (hε : 0 < ε) (c : OMA.S_mo_146057.Space n) : ContDiff ℝ (⊤ : ℕ∞) (bub s ε c) := by
  unfold bub
  have hpos : ∀ x : OMA.S_mo_146057.Space n, 0 < ε ^ 2 + ‖x - c‖ ^ 2 := fun x => by positivity
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : OMA.S_mo_146057.Space n => ε ^ 2 + ‖x - c‖ ^ 2) :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : OMA.S_mo_146057.Space n => ε / (ε ^ 2 + ‖x - c‖ ^ 2)) :=
    contDiff_const.div h1 fun x => (hpos x).ne'
  exact h2.rpow_const_of_ne fun x => (div_pos hε (hpos x)).ne'

/-- Fourier transform of cutoff times bubble -/
noncomputable def ww {n : ℕ} (χ : OMA.S_mo_146057.Space n → ℝ) (s ε : ℝ) (c ξ : OMA.S_mo_146057.Space n) : ℂ :=
  ∫ x, ((χ x : ℂ) * (bub s ε c x : ℂ)) * OMA.S_mo_146057.oscillation (-x) ξ

lemma ww_data {n : ℕ} {χ : OMA.S_mo_146057.Space n → ℝ} (h1 : ContDiff ℝ (⊤ : ℕ∞) χ) (h2 : HasCompactSupport χ)
    {s ε : ℝ} (hε : 0 < ε) (c : OMA.S_mo_146057.Space n) :
    Continuous (ww χ s ε c) ∧ RD (fun ξ => ‖ww χ s ε c ξ‖) := by
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * bub s ε c x) := h1.mul (bub_contDiff hε c)
  have h4 : HasCompactSupport (fun x => χ x * bub s ε c x) := h2.mul_right
  let φ : SchwartzMap (OMA.S_mo_146057.Space n) ℂ := (h4.comp_left (g := fun r : ℝ => (r : ℂ)) rfl).toSchwartzMap (Complex.ofRealCLM.contDiff.comp h3)
  have hφ : ∀ x, φ x = ((χ x * bub s ε c x : ℝ) : ℂ) := fun _ => rfl
  let ψ : SchwartzMap (OMA.S_mo_146057.Space n) ℂ := FourierTransform.fourier φ
  have hψ : (ψ : OMA.S_mo_146057.Space n → ℂ) = FourierTransform.fourier (φ : OMA.S_mo_146057.Space n → ℂ) := SchwartzMap.fourier_coe φ
  have hw : ww χ s ε c = ψ := by
    funext ξ
    rw [hψ, fourier_osc, ww]
    apply integral_congr_ae; refine Eventually.of_forall fun x => ?_
    simp only [hφ]; push_cast; ring
  rw [hw]
  exact ⟨ψ.continuous, rd_schwartz ψ⟩

lemma RD_wt {n : ℕ} {s : ℝ} (hs : 0 < s) {F : OMA.S_mo_146057.Space n → ℂ} (hc : Continuous F) (h : RD (fun ξ => ‖F ξ‖)) :
    Integrable (fun ξ => (wt s ξ : ℂ) * F ξ) ∧ MemLp (fun ξ => (wt s ξ : ℂ) * F ξ) 2 volume := by
  have hm : AEStronglyMeasurable (fun ξ => (wt s ξ : ℂ) * F ξ) volume := by
    have h1 := (measurable_wt (n := n) s)
    have h2 := hc.measurable
    exact (by fun_prop : Measurable fun ξ => (wt s ξ : ℂ) * F ξ).aestronglyMeasurable
  have hb : ∀ ξ, ‖(wt s ξ : ℂ) * F ξ‖ₑ ≤ ENNReal.ofReal ((2 * π) ^ s) * ENNReal.ofReal (‖F ξ‖ * (1 + ‖ξ‖) ^ s) := by
    intro ξ
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_nonneg s ξ)]
    apply ENNReal.ofReal_le_ofReal
    have : wt s ξ ≤ (2 * π) ^ s * (1 + ‖ξ‖) ^ s := by
      unfold wt
      rw [Real.mul_rpow (by positivity) (by positivity)]
      gcongr
      linarith
    calc _ ≤ ((2 * π) ^ s * (1 + ‖ξ‖) ^ s) * ‖F ξ‖ := by gcongr
      _ = _ := by ring
  constructor
  · refine ⟨hm, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono hb) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.lint_ne_top s).lt_top
  · refine mem2_of_lint hm ?_
    rw [← N2_sq]
    refine ENNReal.pow_ne_top (ne_top_of_le_ne_top ?_ (N2_mono hb))
    rw [N2_const_mul ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.N2_ne_top s)

lemma N2_tri {n : ℕ} {μ : Measure (OMA.S_mo_146057.Space n)} {F G : OMA.S_mo_146057.Space n → ℂ} (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) :
    N2 μ (fun x => ‖F x‖ₑ) ≤ N2 μ (fun x => ‖F x - G x‖ₑ) + N2 μ (fun x => ‖G x‖ₑ) := by
  have h := ENNReal.lintegral_Lp_add_le (μ := μ) (p := 2) (hF.sub hG).enorm hG.enorm (by norm_num)
  refine (N2_mono (g := fun x => ‖F x - G x‖ₑ + ‖G x‖ₑ) fun x => ?_).trans ?_
  · calc ‖F x‖ₑ = ‖(F x - G x) + G x‖ₑ := by rw [sub_add_cancel]
      _ ≤ _ := enorm_add_le _ _
  · simpa [N2] using h

/-- numerator: fractional derivative of the unnormalised cutoff bubble -/
noncomputable def HH {n : ℕ} (χ : OMA.S_mo_146057.Space n → ℝ) (s ε : ℝ) (c : OMA.S_mo_146057.Space n) : OMA.S_mo_146057.Space n → ℂ :=
  Finv (fun ξ => (wt s ξ : ℂ) * ww χ s ε c ξ)

lemma HH_limits {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < (n:ℝ) / 2) {χ : OMA.S_mo_146057.Space n → ℝ}
    (h1 : ContDiff ℝ (⊤ : ℕ∞) χ) (h2 : HasCompactSupport χ) {σ : OMA.S_mo_146057.Space n}
    (h3 : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.ball σ δ, χ x = 1) :
    Tendsto (fun t : ℝ => ∫⁻ x, ‖HH χ s (1 - t) (t • σ) x‖ₑ ^ 2) (𝓝[Iio 1] (1:ℝ)) (𝓝 (ENNReal.ofReal (En n s))) ∧
    ∀ η : ℝ, 0 < η → Tendsto (fun t : ℝ => ∫⁻ x in {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}, ‖HH χ s (1 - t) (t • σ) x‖ₑ ^ 2)
      (𝓝[Iio 1] (1:ℝ)) (𝓝 0) := by
  obtain ⟨ψ, hCD⟩ := cutoff_data h1 h2
  obtain ⟨K, κ, hK, hκ, hdiff⟩ := diff_N2 hn hs hsn hCD
  obtain ⟨δ, hδ, hχ⟩ := h3
  have hF : ∀ t ∈ Iio (1:ℝ), Integrable (fun ξ => (wt s ξ : ℂ) * ww χ s (1 - t) (t • σ) ξ) ∧
      MemLp (fun ξ => (wt s ξ : ℂ) * ww χ s (1 - t) (t • σ) ξ) 2 volume := by
    intro t ht
    have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
    obtain ⟨a1, a2⟩ := ww_data h1 h2 (s := s) hε (t • σ)
    exact RD_wt hs a1 a2
  have hbase : ∀ᶠ t in 𝓝[Iio 1] (1:ℝ), N2 volume (fun ξ => ‖(wt s ξ : ℂ) * ww χ s (1 - t) (t • σ) ξ - GG n s (1 - t) (t • σ) ξ‖ₑ) ≤
      ENNReal.ofReal (K * (1 - t) ^ κ) := by
    have hcont : Tendsto (fun t : ℝ => t • σ) (𝓝[Iio 1] 1) (𝓝 σ) := by
      have : Continuous fun t : ℝ => t • σ := by fun_prop
      have h2 := this.tendsto 1
      rw [one_smul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hcont.eventually (Metric.ball_mem_nhds σ hδ)] with t ht ht2
    have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
    have h4 := hdiff (t • σ) (1 - t) (by simp [hχ _ ht2]) hε
    refine le_trans (le_of_eq ?_) h4
    congr 1; funext ξ
    congr 1
    unfold ww GG
    rw [mul_sub]
  have hK0 : Tendsto (fun t : ℝ => ENNReal.ofReal (K * (1 - t) ^ κ)) (𝓝[Iio 1] 1) (𝓝 0) := by
    have : Continuous fun t : ℝ => K * (1 - t) ^ κ :=
      continuous_const.mul ((by fun_prop : Continuous fun t : ℝ => 1 - t).rpow_const fun _ => Or.inr hκ.le)
    have h2 := (ENNReal.continuous_ofReal.comp this).tendsto 1
    simp only [Function.comp, sub_self, Real.zero_rpow hκ.ne', mul_zero, ENNReal.ofReal_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hD : Tendsto (fun t : ℝ => N2 volume (fun ξ => ‖(wt s ξ : ℂ) * ww χ s (1 - t) (t • σ) ξ - GG n s (1 - t) (t • σ) ξ‖ₑ))
      (𝓝[Iio 1] 1) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK0 (Eventually.of_forall fun _ => zero_le) hbase
  constructor
  · set E0 : ℝ≥0∞ := (ENNReal.ofReal (En n s)) ^ (1 / 2 : ℝ) with hE0
    have hE0t : E0 ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hE02 : E0 ^ 2 = ENNReal.ofReal (En n s) := by
      rw [hE0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have hGE : ∀ t ∈ Iio (1:ℝ), N2 volume (fun ξ => ‖GG n s (1 - t) (t • σ) ξ‖ₑ) = E0 := by
      intro t ht
      have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
      unfold N2; rw [GG_lint hn hs hsn hε]
    have hN : Tendsto (fun t : ℝ => N2 volume (fun ξ => ‖(wt s ξ : ℂ) * ww χ s (1 - t) (t • σ) ξ‖ₑ)) (𝓝[Iio 1] 1) (𝓝 E0) := by
      have u1 : Tendsto (fun t : ℝ => N2 volume (fun ξ => ‖(wt s ξ : ℂ) * ww χ s (1 - t) (t • σ) ξ - GG n s (1 - t) (t • σ) ξ‖ₑ) + E0)
          (𝓝[Iio 1] 1) (𝓝 E0) := by simpa using hD.add_const E0
      have u2 : Tendsto (fun t : ℝ => E0 - N2 volume (fun ξ => ‖(wt s ξ : ℂ) * ww χ s (1 - t) (t • σ) ξ - GG n s (1 - t) (t • σ) ξ‖ₑ))
          (𝓝[Iio 1] 1) (𝓝 E0) := by
        simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := E0)) hD (Or.inl hE0t)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u2 u1 ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
        have h5 := N2_tri (GG_int hn hs hsn hε (t • σ)).aestronglyMeasurable (hF t ht).1.aestronglyMeasurable
        rw [hGE t ht] at h5
        rw [tsub_le_iff_left]
        refine h5.trans (le_of_eq ?_)
        congr 2; funext ξ
        rw [← enorm_neg, neg_sub]
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
        have h5 := N2_tri (hF t ht).1.aestronglyMeasurable (GG_int hn hs hsn hε (t • σ)).aestronglyMeasurable
        rwa [hGE t ht] at h5
    have hsq := ((ENNReal.continuous_pow 2).tendsto E0).comp hN
    rw [hE02] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp]
    rw [N2_sq, HH, Finv_lint (hF t ht).1 (hF t ht).2]
  · intro η hη
    have hV := V_conc hn hs hsn σ hη
    have hV2 : Tendsto (fun t : ℝ => N2 (volume.restrict {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}) (fun x => ‖Finv (GG n s (1 - t) (t • σ)) x‖ₑ))
        (𝓝[Iio 1] 1) (𝓝 0) := by
      have := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hV
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at this
      exact this
    have hsum := hD.add hV2
    rw [add_zero] at hsum
    have hN : Tendsto (fun t : ℝ => N2 (volume.restrict {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}) (fun x => ‖HH χ s (1 - t) (t • σ) x‖ₑ))
        (𝓝[Iio 1] 1) (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
      obtain ⟨i1, m1⟩ := hF t ht
      have i2 := GG_int hn hs hsn hε (t • σ)
      have m2 := GG_mem hn hs hsn hε (t • σ)
      have h5 := N2_tri (μ := volume.restrict {x : OMA.S_mo_146057.Space n | η ≤ ‖x - σ‖}) (F := HH χ s (1 - t) (t • σ))
        (G := Finv (GG n s (1 - t) (t • σ))) (Finv_cont i1).aestronglyMeasurable (Finv_cont i2).aestronglyMeasurable
      refine h5.trans (add_le_add ?_ le_rfl)
      rw [← Finv_N2 (F := fun ξ => (wt s ξ : ℂ) * ww χ s (1 - t) (t • σ) ξ - GG n s (1 - t) (t • σ) ξ) (i1.sub i2) (m1.sub m2)]
      have h6 : ∀ x, Finv (fun ξ => (wt s ξ : ℂ) * ww χ s (1 - t) (t • σ) ξ - GG n s (1 - t) (t • σ) ξ) x =
          HH χ s (1 - t) (t • σ) x - Finv (GG n s (1 - t) (t • σ)) x := fun x => Finv_sub i1 i2 x
      simp only [h6]
      unfold N2
      exact ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
    have hsq := ((ENNReal.continuous_pow 2).tendsto 0).comp hN
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    refine hsq.congr' (Eventually.of_forall fun t => ?_)
    simp only [Function.comp]
    rw [N2_sq]

/-! ### Part PN -/


noncomputable def NN {n : ℕ} (s t : ℝ) (σ : OMA.S_mo_146057.Space n) (χ : OMA.S_mo_146057.Space n → ℝ) : ℝ :=
  lpNorm (fun x => χ x * OMA.S_mo_146057.bubble s t σ x) (ENNReal.ofReal (2 * (n:ℝ) / ((n:ℝ) - 2 * s))) volume

lemma bubble_eq {n : ℕ} (s t : ℝ) (σ x : OMA.S_mo_146057.Space n) : OMA.S_mo_146057.bubble s t σ x = bub s (1 - t) (t • σ) x := by
  unfold OMA.S_mo_146057.bubble bub
  congr 1; ring

lemma frac_eq {n : ℕ} (s t : ℝ) (σ : OMA.S_mo_146057.Space n) (χ : OMA.S_mo_146057.Space n → ℝ) (x : OMA.S_mo_146057.Space n) :
    OMA.S_mo_146057.fractionalDerivative s (OMA.S_mo_146057.normalizedBubble s t σ χ) x =
      (((NN s t σ χ)⁻¹ : ℝ) : ℂ) * HH χ s (1 - t) (t • σ) x := by
  unfold OMA.S_mo_146057.fractionalDerivative HH Finv
  rw [← integral_const_mul]
  apply integral_congr_ae; refine Eventually.of_forall fun ξ => ?_
  simp only
  have h1 : ∫ y, (OMA.S_mo_146057.normalizedBubble s t σ χ y : ℂ) * OMA.S_mo_146057.oscillation (-y) ξ =
      (((NN s t σ χ)⁻¹ : ℝ) : ℂ) * ww χ s (1 - t) (t • σ) ξ := by
    unfold ww
    rw [← integral_const_mul]
    apply integral_congr_ae; refine Eventually.of_forall fun y => ?_
    simp only [OMA.S_mo_146057.normalizedBubble]
    rw [← NN, ← bubble_eq]
    push_cast; ring
  rw [h1]
  have h2 : (((2 * π * ‖ξ‖) ^ s : ℝ) : ℂ) = (wt s ξ : ℂ) := rfl
  rw [h2]; ring

lemma NN_tendsto {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hsn : s < (n:ℝ) / 2) {χ : OMA.S_mo_146057.Space n → ℝ}
    (h1 : ContDiff ℝ (⊤ : ℕ∞) χ) (h2 : HasCompactSupport χ) {σ : OMA.S_mo_146057.Space n} (h3 : χ σ = 1) :
    Tendsto (fun t => NN s t σ χ) (𝓝[Iio 1] (1:ℝ)) (𝓝 (Nq n ^ (((n:ℝ) - 2 * s) / (2 * (n:ℝ))))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : 0 < (n:ℝ) - 2 * s := by linarith
  have hq : 0 < 2 * (n:ℝ) / ((n:ℝ) - 2 * s) := by positivity
  have hc := crit_tendsto hn h1.continuous h2 h3 hq
  have hp := hc.rpow_const (p := ((n:ℝ) - 2 * s) / (2 * (n:ℝ))) (Or.inl (Nq_pos hn).ne')
  refine hp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
  have hw : Continuous (fun x => χ x * OMA.S_mo_146057.bubble s t σ x) := by
    have : (fun x => χ x * OMA.S_mo_146057.bubble s t σ x) = fun x => χ x * bub s (1 - t) (t • σ) x :=
      funext fun x => by rw [bubble_eq]
    rw [this]
    exact h1.continuous.mul (bub_contDiff hε _).continuous
  unfold NN
  rw [lpNorm_eq_integral_norm_rpow_toReal (by simpa using hq) ENNReal.ofReal_ne_top hw.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  have e1 : (2 * (n:ℝ) / ((n:ℝ) - 2 * s))⁻¹ = ((n:ℝ) - 2 * s) / (2 * (n:ℝ)) := by rw [inv_div]
  rw [e1]
  congr 1
  apply integral_congr_ae; refine Eventually.of_forall fun x => ?_
  simp only
  have hb : 0 ≤ (1 - t) / ((1 - t) ^ 2 + ‖x - t • σ‖ ^ 2) := by positivity
  rw [norm_mul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  congr 1
  unfold OMA.S_mo_146057.bubble
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul hb]
  congr 1
  field_simp

lemma const_eq {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hsn : s < (n:ℝ) / 2) :
    ((Nq n ^ (((n:ℝ) - 2 * s) / (2 * (n:ℝ))))⁻¹) ^ 2 * En n s = OMA.S_mo_146057.sobolevConstant n s := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hN := Nq_pos hn
  have h3 := Real.Gamma_pos_of_pos hn'
  have h4 := Real.Gamma_pos_of_pos (show 0 < (n:ℝ) / 2 by positivity)
  have e1 : ((Nq n ^ (((n:ℝ) - 2 * s) / (2 * (n:ℝ))))⁻¹) ^ 2 * Nq n = Nq n ^ (2 * s / (n:ℝ)) := by
    rw [← Real.rpow_neg hN.le, ← Real.rpow_natCast, ← Real.rpow_mul hN.le]
    nth_rewrite 2 [← Real.rpow_one (Nq n)]
    rw [← Real.rpow_add hN]
    congr 1; push_cast; field_simp; ring
  have e2 : Nq n ^ (2 * s / (n:ℝ)) = π ^ s * (Real.Gamma ((n:ℝ) / 2) / Real.Gamma (n:ℝ)) ^ (2 * s / (n:ℝ)) := by
    unfold Nq
    rw [mul_div_assoc, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul pi_pos.le]
    congr 2; field_simp
  have e3 : ((n:ℝ) - 2 * s) / 2 = (n:ℝ) / 2 - s := by ring
  unfold OMA.S_mo_146057.sobolevConstant En
  rw [e3]
  calc _ = 2 ^ (2 * s) * (Real.Gamma (((n:ℝ) + 2 * s) / 2) / Real.Gamma ((n:ℝ) / 2 - s)) *
        (((Nq n ^ (((n:ℝ) - 2 * s) / (2 * (n:ℝ))))⁻¹) ^ 2 * Nq n) := by ring
    _ = _ := by rw [e1, e2]; ring

lemma sq_int_eq {n : ℕ} {H : OMA.S_mo_146057.Space n → ℂ} (hH : Continuous H) (μ : Measure (OMA.S_mo_146057.Space n)) :
    ∫ x, ‖H x‖ ^ 2 ∂μ = (∫⁻ x, ‖H x‖ₑ ^ 2 ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => by positivity)
    (by fun_prop : Continuous fun x => ‖H x‖ ^ 2).aestronglyMeasurable]
  congr 1
  apply lintegral_congr; intro x
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]


end OMA.P146057


open OMA.P146057 in
theorem OMA.solution : type_of% @OMA.S_mo_146057.main := by
  intro n s hn hs hsn Ω σ χ hΩo hΩc hσ hσ1 hχ hχc hχs hχ1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hχσ : χ σ = 1 := by
    obtain ⟨δ, hδ, h⟩ := hχ1
    exact h σ (Metric.mem_ball_self hδ)
  obtain ⟨L1, L2⟩ := HH_limits hn hs hsn hχ hχc hχ1
  have hNt := NN_tendsto hn hsn hχ hχc hχσ
  have hNpos : 0 < Nq n ^ (((n:ℝ) - 2 * s) / (2 * (n:ℝ))) := Real.rpow_pos_of_pos (Nq_pos hn) _
  have hNi := (hNt.inv₀ hNpos.ne').pow 2
  have hcont : ∀ t ∈ Iio (1:ℝ), Continuous (HH χ s (1 - t) (t • σ)) := by
    intro t ht
    have hε : 0 < 1 - t := by have : t < 1 := ht; linarith
    obtain ⟨a1, a2⟩ := ww_data hχ hχc (s := s) hε (t • σ)
    exact Finv_cont (RD_wt hs a1 a2).1
  have hρ : ∀ t x, ‖OMA.S_mo_146057.fractionalDerivative s (OMA.S_mo_146057.normalizedBubble s t σ χ) x‖ ^ 2 =
      ((NN s t σ χ)⁻¹) ^ 2 * ‖HH χ s (1 - t) (t • σ) x‖ ^ 2 := by
    intro t x
    rw [frac_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hS : 0 < OMA.S_mo_146057.sobolevConstant n s := by
    rw [← const_eq hn hsn]
    have := En_pos hn hs hsn
    positivity
  have key := concentration (σ := σ) hΩo (hΩc.isBounded.subset subset_closure) hσ
    (ρ := fun t x => ‖OMA.S_mo_146057.fractionalDerivative s (OMA.S_mo_146057.normalizedBubble s t σ χ) x‖ ^ 2)
    (l := 𝓝[Iio 1] (1:ℝ)) (S := OMA.S_mo_146057.sobolevConstant n s)
    (fun t x => by positivity) ?_ hS ?_ ?_
  · exact key
  · filter_upwards [self_mem_nhdsWithin, L1.eventually_lt_const (ENNReal.ofReal_lt_top)] with t ht hlt
    simp only [hρ]
    apply Integrable.const_mul
    have hc := hcont t ht
    refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mp (mem2_of_lint hc.aestronglyMeasurable hlt.ne)
  · simp only [hρ]
    have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp L1
    rw [ENNReal.toReal_ofReal (En_pos hn hs hsn).le] at h1
    have h2 := hNi.mul h1
    rw [const_eq hn hsn] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [integral_const_mul, sq_int_eq (hcont t ht)]
    rfl
  · intro η hη
    simp only [hρ]
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (L2 η hη)
    rw [ENNReal.toReal_zero] at h1
    have h2 := hNi.mul h1
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [integral_const_mul, sq_int_eq (hcont t ht)]
    rfl