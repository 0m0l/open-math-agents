import OMAStatements.S_mo_257447

-- Problem: Is there any orthogonal basis set that satisfies an integral equation appearing in physics?
-- Upstream: formal-conjectures statements/mo-257447.lean:0 (declaration OMA.S_mo_257447.main)
-- Credit: @meishijin10086
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

noncomputable section

namespace MO257447

open MeasureTheory Set Filter Topology BigOperators
open scoped RealInnerProductSpace

/-! ### Section 1: Kernel and elementary Taylor remainder bounds -/

def K (x y : ℝ) : ℝ := Real.exp (-(x * y)) / Real.cosh y

def P (n : ℕ) (x y : ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, (-(x * y)) ^ k / (k.factorial : ℝ)) / Real.cosh y

lemma exp_sub_sum_le (t : ℝ) (n : ℕ) :
    |Real.exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ)| ≤
      |t| ^ n * Real.exp |t| / (n.factorial : ℝ) := by
  have hsum_t : HasSum (fun k : ℕ => t ^ k / (k.factorial : ℝ)) (Real.exp t) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t
  have hsum_abs : HasSum (fun k : ℕ => |t| ^ k / (k.factorial : ℝ)) (Real.exp |t|) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) |t|
  have hsplit := hsum_t.summable.sum_add_tsum_nat_add n
  rw [hsum_t.tsum_eq] at hsplit
  have hdiff : Real.exp t - ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ) =
      ∑' m : ℕ, t ^ (m + n) / ((m + n).factorial : ℝ) := by
    linarith
  rw [hdiff]
  have hs_shift : Summable (fun m : ℕ => |t| ^ (m + n) / ((m + n).factorial : ℝ)) :=
    (summable_nat_add_iff n).2 hsum_abs.summable
  have hs_norm : Summable (fun m : ℕ => ‖t ^ (m + n) / ((m + n).factorial : ℝ)‖) := by
    refine hs_shift.congr (fun m => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  have h1 : |∑' m : ℕ, t ^ (m + n) / ((m + n).factorial : ℝ)| ≤
      ∑' m : ℕ, |t| ^ (m + n) / ((m + n).factorial : ℝ) := by
    simpa [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast] using norm_tsum_le_tsum_norm hs_norm
  have hbound : ∀ m : ℕ,
      |t| ^ (m + n) / ((m + n).factorial : ℝ) ≤
        (|t| ^ n / (n.factorial : ℝ)) * (|t| ^ m / (m.factorial : ℝ)) := by
    intro m
    have hdvd : m.factorial * n.factorial ∣ (m + n).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add m n
    have hle_nat : m.factorial * n.factorial ≤ (m + n).factorial :=
      Nat.le_of_dvd (Nat.factorial_pos (m + n)) hdvd
    have hle_real : (m.factorial : ℝ) * (n.factorial : ℝ) ≤ ((m + n).factorial : ℝ) := by
      exact_mod_cast hle_nat
    have hpos1 : (0 : ℝ) < (m.factorial : ℝ) * (n.factorial : ℝ) := by positivity
    have hmul : |t| ^ (m + n) / ((m + n).factorial : ℝ) ≤
        |t| ^ (m + n) / ((m.factorial : ℝ) * (n.factorial : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) hpos1 hle_real
    calc |t| ^ (m + n) / ((m + n).factorial : ℝ)
        ≤ |t| ^ (m + n) / ((m.factorial : ℝ) * (n.factorial : ℝ)) := hmul
      _ = (|t| ^ n / (n.factorial : ℝ)) * (|t| ^ m / (m.factorial : ℝ)) := by
          rw [pow_add]; ring
  have hs_rhs : Summable (fun m : ℕ => (|t| ^ n / (n.factorial : ℝ)) * (|t| ^ m / (m.factorial : ℝ))) :=
    hsum_abs.summable.mul_left _
  have h2 : ∑' m : ℕ, |t| ^ (m + n) / ((m + n).factorial : ℝ) ≤
      ∑' m : ℕ, (|t| ^ n / (n.factorial : ℝ)) * (|t| ^ m / (m.factorial : ℝ)) :=
    hs_shift.tsum_le_tsum hbound hs_rhs
  rw [tsum_mul_left, hsum_abs.tsum_eq] at h2
  linarith [h1, h2, show (|t| ^ n / (n.factorial : ℝ)) * Real.exp |t| =
    |t| ^ n * Real.exp |t| / (n.factorial : ℝ) by ring]

lemma tendsto_pow_div_factorial_zero (W : ℝ) :
    Tendsto (fun n : ℕ => W ^ n / (n.factorial : ℝ)) atTop (nhds 0) :=
  (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) W).summable.tendsto_atTop_zero

lemma continuous_K : Continuous (fun p : ℝ × ℝ => K p.1 p.2) := by
  unfold K
  exact (Real.continuous_exp.comp (continuous_fst.mul continuous_snd).neg).div
    (Real.continuous_cosh.comp continuous_snd) (fun p => (Real.cosh_pos p.2).ne')

lemma abs_K_le {W x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-W) W) :
    |K x y| ≤ Real.exp W := by
  unfold K
  have hcosh : 1 ≤ Real.cosh y := Real.one_le_cosh y
  have hcosh_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hxy : |x * y| ≤ W := by
    rw [abs_mul]
    have hx' : |x| ≤ 1 := abs_le.2 hx
    have hy' : |y| ≤ W := abs_le.2 hy
    nlinarith [abs_nonneg x, abs_nonneg y]
  have hneg : -(x * y) ≤ W := by
    have := neg_le_abs (x * y)
    linarith
  rw [abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hcosh_pos]
  calc Real.exp (-(x * y)) / Real.cosh y
      ≤ Real.exp (-(x * y)) / 1 := div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one hcosh
    _ = Real.exp (-(x * y)) := div_one _
    _ ≤ Real.exp W := Real.exp_le_exp.2 hneg

lemma abs_K_sub_P_le {W x y : ℝ} (hW : 0 ≤ W) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-W) W) (n : ℕ) :
    |K x y - P n x y| ≤ |x| ^ n * W ^ n * Real.exp W / (n.factorial : ℝ) := by
  unfold K P
  rw [← sub_div, abs_div, abs_of_pos (Real.cosh_pos y)]
  have hcosh : 1 ≤ Real.cosh y := Real.one_le_cosh y
  have h1 : |Real.exp (-(x * y)) - ∑ k ∈ Finset.range n, (-(x * y)) ^ k / (k.factorial : ℝ)| /
      Real.cosh y ≤
      |Real.exp (-(x * y)) - ∑ k ∈ Finset.range n, (-(x * y)) ^ k / (k.factorial : ℝ)| := by
    calc _ ≤ _ / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hcosh
      _ = _ := div_one _
  have h2 := exp_sub_sum_le (-(x * y)) n
  rw [abs_neg, abs_mul] at h2
  have hx' : |x| ≤ 1 := abs_le.2 hx
  have hy' : |y| ≤ W := abs_le.2 hy
  have hxy : |x| * |y| ≤ W := by nlinarith [abs_nonneg x, abs_nonneg y]
  have hpow : (|x| * |y|) ^ n ≤ |x| ^ n * W ^ n := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy' n) (by positivity)
  have hexp : Real.exp (|x| * |y|) ≤ Real.exp W := Real.exp_le_exp.2 hxy
  have h3 : (|x| * |y|) ^ n * Real.exp (|x| * |y|) / (n.factorial : ℝ) ≤
      |x| ^ n * W ^ n * Real.exp W / (n.factorial : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
  linarith

lemma abs_K_sub_P_le_unif {W x y : ℝ} (hW : 0 ≤ W) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-W) W) (n : ℕ) :
    |K x y - P n x y| ≤ W ^ n * Real.exp W / (n.factorial : ℝ) := by
  have h1 := abs_K_sub_P_le hW hx hy n
  have hx' : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) (abs_le.2 hx)
  have h2 : |x| ^ n * W ^ n * Real.exp W / (n.factorial : ℝ) ≤
      1 * W ^ n * Real.exp W / (n.factorial : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right hx' (by positivity)
  rw [one_mul] at h2
  exact h1.trans h2

/-! ### Section 2: L2 spaces on closed intervals and polynomial density -/

abbrev μIcc (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

abbrev L2Icc (a b : ℝ) := Lp ℝ 2 (μIcc a b)

instance instIsFiniteMeasure_μIcc (a b : ℝ) : IsFiniteMeasure (μIcc a b) := by
  constructor
  simp [μIcc]

lemma intervalIntegral_eq_integral_μIcc {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x, f x ∂(μIcc a b) := by
  rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

lemma inner_L2Icc_eq_integral {a b : ℝ} (f g : L2Icc a b) :
    inner ℝ f g = ∫ x, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂(μIcc a b) := by
  rw [MeasureTheory.L2.inner_def]
  congr 1; ext x; simp [mul_comm]

lemma memLp_of_continuousOn {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (μIcc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hC x hx

lemma integrable_of_memLp_two {a b : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (μIcc a b)) :
    Integrable f (μIcc a b) :=
  hf.integrable one_le_two

lemma norm_sq_L2Icc_eq_integral {a b : ℝ} (f : L2Icc a b) :
    ‖f‖ ^ 2 = ∫ x, ((f : ℝ → ℝ) x) ^ 2 ∂(μIcc a b) := by
  rw [← real_inner_self_eq_norm_sq, inner_L2Icc_eq_integral]
  congr 1; ext x; ring

lemma integral_const_μIcc {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    ∫ _x, c ∂(μIcc a b) = (b - a) * c := by
  rw [integral_const, smul_eq_mul]
  congr 1
  simp [μIcc, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]

lemma integral_abs_le_sqrt_mul_norm {a b : ℝ} (hab : a ≤ b) (g : L2Icc a b) :
    ∫ x, |(g : ℝ → ℝ) x| ∂(μIcc a b) ≤ Real.sqrt (b - a) * ‖g‖ := by
  let oneF : L2Icc a b := (memLp_of_continuousOn (a := a) (b := b) continuousOn_const).toLp (fun _ => (1 : ℝ))
  let absG : L2Icc a b := (MemLp.norm (Lp.memLp g)).toLp (fun x => |(g : ℝ → ℝ) x|)
  have hone_norm : ‖oneF‖ = Real.sqrt (b - a) := by
    have hsq : ‖oneF‖ ^ 2 = b - a := by
      rw [norm_sq_L2Icc_eq_integral]
      have hae : (oneF : ℝ → ℝ) =ᵐ[μIcc a b] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
      have heq : (fun x => ((oneF : ℝ → ℝ) x) ^ 2) =ᵐ[μIcc a b] fun _ => (1 : ℝ) := by
        filter_upwards [hae] with x hx; simp [hx]
      rw [integral_congr_ae heq, integral_const_μIcc hab, mul_one]
    have hnn : 0 ≤ ‖oneF‖ := norm_nonneg _
    rw [← Real.sqrt_sq hnn, hsq]
  have habs_norm : ‖absG‖ = ‖g‖ := by
    have hsq : ‖absG‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [norm_sq_L2Icc_eq_integral, norm_sq_L2Icc_eq_integral]
      have hae : (absG : ℝ → ℝ) =ᵐ[μIcc a b] fun x => |(g : ℝ → ℝ) x| := MemLp.coeFn_toLp _
      have heq : (fun x => ((absG : ℝ → ℝ) x) ^ 2) =ᵐ[μIcc a b] fun x => ((g : ℝ → ℝ) x) ^ 2 := by
        filter_upwards [hae] with x hx; rw [hx, sq_abs]
      exact integral_congr_ae heq
    nlinarith [norm_nonneg absG, norm_nonneg g]
  have hinner : inner ℝ oneF absG = ∫ x, |(g : ℝ → ℝ) x| ∂(μIcc a b) := by
    rw [inner_L2Icc_eq_integral]
    have h1 : (oneF : ℝ → ℝ) =ᵐ[μIcc a b] fun _ => (1 : ℝ) := MemLp.coeFn_toLp _
    have h2 : (absG : ℝ → ℝ) =ᵐ[μIcc a b] fun x => |(g : ℝ → ℝ) x| := MemLp.coeFn_toLp _
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, one_mul]
  calc ∫ x, |(g : ℝ → ℝ) x| ∂(μIcc a b)
      = inner ℝ oneF absG := hinner.symm
    _ ≤ |inner ℝ oneF absG| := le_abs_self _
    _ ≤ ‖oneF‖ * ‖absG‖ := abs_real_inner_le_norm oneF absG
    _ = Real.sqrt (b - a) * ‖g‖ := by rw [hone_norm, habs_norm]

lemma eqOn_zero_of_continuousOn_ae_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hae : f =ᵐ[μIcc a b] 0) :
    ∀ x ∈ Icc a b, f x = 0 := by
  intro x hx
  by_contra hfx
  have hcont : ContinuousWithinAt f (Icc a b) x := hf x hx
  have hmem : {y : ℝ | y ≠ 0} ∈ nhds (f x) := isOpen_ne.mem_nhds hfx
  have hpre : f ⁻¹' {y : ℝ | y ≠ 0} ∈ nhdsWithin x (Icc a b) := hcont hmem
  rw [Metric.mem_nhdsWithin_iff] at hpre
  obtain ⟨δ, hδ, hsub⟩ := hpre
  let l : ℝ := max a (x - δ / 2)
  let r : ℝ := min b (x + δ / 2)
  have hlr : l < r := by
    simp only [l, r, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith [hx.2, hδ]⟩, ⟨by linarith [hx.1, hδ], by linarith [hδ]⟩⟩
  have hIoo_sub : Ioo l r ⊆ Icc a b ∩ {y : ℝ | f y ≠ 0} := by
    intro y hy
    have hyIcc : y ∈ Icc a b := ⟨le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩
    have hyBall : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : x - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have h2 : y < x + δ / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
      constructor <;> linarith
    exact ⟨hyIcc, hsub ⟨hyBall, hyIcc⟩⟩
  have hzero : μIcc a b {y : ℝ | f y ≠ 0} = 0 := by
    rw [← ae_iff]
    exact hae
  have hmeas_pos : 0 < volume (Ioo l r) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hlr)
  have hle : volume (Ioo l r) ≤ μIcc a b {y : ℝ | f y ≠ 0} := by
    rw [μIcc, Measure.restrict_apply' measurableSet_Icc]
    have hsub' : Ioo l r ⊆ {y : ℝ | f y ≠ 0} ∩ Icc a b := by
      intro y hy; exact ⟨(hIoo_sub hy).2, (hIoo_sub hy).1⟩
    exact measure_mono hsub'
  rw [hzero] at hle
  exact (not_lt_of_ge hle) hmeas_pos

lemma ae_eq_zero_of_integral_pow_mul_eq_zero {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh : MemLp h 2 (μIcc a b))
    (hmom : ∀ k : ℕ, ∫ t, t ^ k * h t ∂(μIcc a b) = 0) :
    h =ᵐ[μIcc a b] 0 := by
  have hint_h : Integrable h (μIcc a b) := integrable_of_memLp_two hh
  have hpoly : ∀ p : Polynomial ℝ, ∫ t, p.eval t * h t ∂(μIcc a b) = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have h1 : Integrable (fun t => p.eval t * h t) (μIcc a b) := by
        have hp' : MemLp (fun t => p.eval t) 2 (μIcc a b) :=
          memLp_of_continuousOn p.continuous.continuousOn
        exact hp'.integrable_mul hh
      have h2 : Integrable (fun t => q.eval t * h t) (μIcc a b) := by
        have hq' : MemLp (fun t => q.eval t) 2 (μIcc a b) :=
          memLp_of_continuousOn q.continuous.continuousOn
        exact hq'.integrable_mul hh
      have hcongr : (fun t => (p + q).eval t * h t) =
          (fun t => p.eval t * h t + q.eval t * h t) := by
        ext t; simp [Polynomial.eval_add, add_mul]
      rw [hcongr, integral_add h1 h2, hp, hq, add_zero]
    | monomial n c =>
      have hcongr : (fun t => (Polynomial.monomial n c).eval t * h t) =
          (fun t => c * (t ^ n * h t)) := by
        ext t; simp [Polynomial.eval_monomial]; ring
      rw [hcongr, integral_const_mul, hmom n, mul_zero]
  have hcont : ∀ φ : ℝ → ℝ, Continuous φ → ∫ t, φ t * h t ∂(μIcc a b) = 0 := by
    intro φ hφ
    by_contra hne
    have hpos : 0 < |∫ t, φ t * h t ∂(μIcc a b)| := abs_pos.2 hne
    let M : ℝ := ∫ t, |h t| ∂(μIcc a b)
    have hM_nn : 0 ≤ M := integral_nonneg (fun _ => abs_nonneg _)
    let ε : ℝ := |∫ t, φ t * h t ∂(μIcc a b)| / (2 * (M + 1))
    have hε : 0 < ε := by positivity
    let φC : C(Icc a b, ℝ) := ⟨fun x => φ x.1, hφ.comp continuous_subtype_val⟩
    obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap a b φC ε hε
    have hp_bound : ∀ t ∈ Icc a b, |φ t - p.eval t| ≤ ε := by
      intro t ht
      have h1 := ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Icc a b) - φC) ⟨t, ht⟩
      have h2 : |(p.eval t) - φ t| ≤ ε := by
        simpa [Real.norm_eq_abs, φC, Polynomial.toContinuousMapOn_apply] using h1.trans hp.le
      rwa [abs_sub_comm] at h2
    have hφh : Integrable (fun t => φ t * h t) (μIcc a b) :=
      (memLp_of_continuousOn hφ.continuousOn).integrable_mul hh
    have hph : Integrable (fun t => p.eval t * h t) (μIcc a b) :=
      (memLp_of_continuousOn p.continuous.continuousOn).integrable_mul hh
    have hsub_eq : ∫ t, φ t * h t ∂(μIcc a b) = ∫ t, (φ t - p.eval t) * h t ∂(μIcc a b) := by
      have hcongr : (fun t => (φ t - p.eval t) * h t) =
          (fun t => φ t * h t - p.eval t * h t) := by ext t; ring
      rw [hcongr, integral_sub hφh hph, hpoly p, sub_zero]
    have hle : |∫ t, φ t * h t ∂(μIcc a b)| ≤ ε * M := by
      rw [hsub_eq]
      calc |∫ t, (φ t - p.eval t) * h t ∂(μIcc a b)|
          ≤ ∫ t, |(φ t - p.eval t) * h t| ∂(μIcc a b) := abs_integral_le_integral_abs
        _ ≤ ∫ t, ε * |h t| ∂(μIcc a b) := by
            refine integral_mono_ae ((hφh.sub hph).congr (Filter.Eventually.of_forall fun t => by simp [Pi.sub_apply]; ring)).norm
              (hint_h.norm.const_mul ε) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hp_bound t ht) (abs_nonneg _)
        _ = ε * M := integral_const_mul ε _
    have hlt : ε * M < |∫ t, φ t * h t ∂(μIcc a b)| := by
      have h1 : ε * M < ε * (2 * (M + 1)) := by nlinarith
      have h2 : ε * (2 * (M + 1)) = |∫ t, φ t * h t ∂(μIcc a b)| := by
        dsimp only [ε]; field_simp
      linarith
    linarith
  -- Show hh.toLp h = 0 via continuous compactly supported approximation in L2(volume)
  let hLp : L2Icc a b := hh.toLp h
  have hLp_zero : hLp = 0 := by
    by_contra hne
    have hnorm_pos : 0 < ‖hLp‖ := norm_pos_iff.2 hne
    let ε : ℝ := ‖hLp‖ / 2
    have hε : 0 < ε := by positivity
    let h_ind : ℝ → ℝ := (Icc a b).indicator h
    have hh_ind : MemLp h_ind 2 volume :=
      (memLp_indicator_iff_restrict measurableSet_Icc).2 hh
    have hε_ne : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
    obtain ⟨φ, _, hφ_eLp, hφ_cont, _⟩ :=
      hh_ind.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε_ne
    let φLp : L2Icc a b := (memLp_of_continuousOn hφ_cont.continuousOn).toLp φ
    have hdist : ‖hLp - φLp‖ ≤ ε := by
      have h1 : eLpNorm (h - φ) 2 (μIcc a b) ≤ ENNReal.ofReal ε := by
        have hae : (h - φ) =ᵐ[μIcc a b] (h_ind - φ) := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          simp [h_ind, ht]
        rw [eLpNorm_congr_ae hae]
        exact (eLpNorm_restrict_le _ _ _ _).trans hφ_eLp
      have h2 : ‖hLp - φLp‖ = (eLpNorm (h - φ) 2 (μIcc a b)).toReal := by
        rw [Lp.norm_def]
        congr 1
        refine eLpNorm_congr_ae ?_
        have hsub : ((hLp - φLp : L2Icc a b) : ℝ → ℝ) =ᵐ[μIcc a b]
            ((hLp : ℝ → ℝ) - (φLp : ℝ → ℝ)) := Lp.coeFn_sub hLp φLp
        filter_upwards [hsub, MemLp.coeFn_toLp hh,
          MemLp.coeFn_toLp (memLp_of_continuousOn hφ_cont.continuousOn)] with t ht1 ht2 ht3
        change ((hLp - φLp : L2Icc a b) : ℝ → ℝ) t = h t - φ t
        rw [ht1, Pi.sub_apply]
        change (hh.toLp h : ℝ → ℝ) t - ((memLp_of_continuousOn hφ_cont.continuousOn).toLp φ : ℝ → ℝ) t = h t - φ t
        rw [ht2, ht3]
      rw [h2]
      calc (eLpNorm (h - φ) 2 (μIcc a b)).toReal
          ≤ (ENNReal.ofReal ε).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        _ = ε := ENNReal.toReal_ofReal hε.le
    have horth : inner ℝ φLp hLp = 0 := by
      rw [inner_L2Icc_eq_integral]
      have hae : (fun t => (φLp : ℝ → ℝ) t * (hLp : ℝ → ℝ) t) =ᵐ[μIcc a b]
          (fun t => φ t * h t) := by
        filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn hφ_cont.continuousOn),
          MemLp.coeFn_toLp hh] with t ht1 ht2
        rw [ht1, ht2]
      rw [integral_congr_ae hae]
      exact hcont φ hφ_cont
    have hsq : ‖hLp‖ ^ 2 ≤ ε * ‖hLp‖ := by
      calc ‖hLp‖ ^ 2 = inner ℝ hLp hLp := (real_inner_self_eq_norm_sq hLp).symm
        _ = inner ℝ (hLp - φLp) hLp := by rw [inner_sub_left, horth, sub_zero]
        _ ≤ |inner ℝ (hLp - φLp) hLp| := le_abs_self _
        _ ≤ ‖hLp - φLp‖ * ‖hLp‖ := abs_real_inner_le_norm _ _
        _ ≤ ε * ‖hLp‖ := mul_le_mul_of_nonneg_right hdist (norm_nonneg _)
    dsimp only [ε] at hsq
    nlinarith
  have hae1 : (hLp : ℝ → ℝ) =ᵐ[μIcc a b] h := MemLp.coeFn_toLp hh
  have hae2 : (hLp : ℝ → ℝ) =ᵐ[μIcc a b] 0 := by
    rw [hLp_zero]; exact Lp.coeFn_zero ℝ 2 (μIcc a b)
  exact hae1.symm.trans hae2

/-! ### Section 3: Integral operators T, Tadj, Taylor truncations, injectivity -/

def T_fun (W : ℝ) (g : L2Icc (-W) W) (x : ℝ) : ℝ :=
  ∫ y, K x y * (g : ℝ → ℝ) y ∂(μIcc (-W) W)

def Tadj_fun (f : L2Icc (-1) 1) (y : ℝ) : ℝ :=
  ∫ x, K x y * (f : ℝ → ℝ) x ∂(μIcc (-1) 1)

lemma integrable_K_mul_g {W : ℝ} (x : ℝ) (g : L2Icc (-W) W) :
    Integrable (fun y => K x y * (g : ℝ → ℝ) y) (μIcc (-W) W) :=
  (memLp_of_continuousOn (continuous_K.comp (continuous_const.prodMk continuous_id)).continuousOn).integrable_mul
    (Lp.memLp g)

lemma integrable_K_mul_f (y : ℝ) (f : L2Icc (-1) 1) :
    Integrable (fun x => K x y * (f : ℝ → ℝ) x) (μIcc (-1) 1) :=
  (memLp_of_continuousOn (continuous_K.comp (continuous_id.prodMk continuous_const)).continuousOn).integrable_mul
    (Lp.memLp f)

lemma continuousOn_T_fun {W : ℝ} (hW : 0 < W) (g : L2Icc (-W) W) :
    ContinuousOn (T_fun W g) (Icc (-1 : ℝ) 1) := by
  have hcont_sub : Continuous (fun x : Icc (-1 : ℝ) 1 => T_fun W g x.1) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun y => Real.exp W * |(g : ℝ → ℝ) y|) ?_ ?_ ?_ ?_
    · intro x
      exact (integrable_K_mul_g x.1 g).aestronglyMeasurable
    · intro x
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_K_le x.2 hy) (abs_nonneg _)
    · exact (integrable_of_memLp_two (Lp.memLp g)).norm.const_mul (Real.exp W)
    · refine Filter.Eventually.of_forall fun y => ?_
      exact (continuous_K.comp ((continuous_subtype_val.prodMk continuous_const))).mul continuous_const
  exact continuousOn_iff_continuous_restrict.2 hcont_sub

lemma continuousOn_Tadj_fun {W : ℝ} (hW : 0 < W) (f : L2Icc (-1) 1) :
    ContinuousOn (Tadj_fun f) (Icc (-W) W) := by
  have hcont_sub : Continuous (fun y : Icc (-W) W => Tadj_fun f y.1) := by
    refine MeasureTheory.continuous_of_dominated
      (bound := fun x => Real.exp W * |(f : ℝ → ℝ) x|) ?_ ?_ ?_ ?_
    · intro y
      exact (integrable_K_mul_f y.1 f).aestronglyMeasurable
    · intro y
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_K_le hx y.2) (abs_nonneg _)
    · exact (integrable_of_memLp_two (Lp.memLp f)).norm.const_mul (Real.exp W)
    · refine Filter.Eventually.of_forall fun x => ?_
      exact (continuous_K.comp (continuous_const.prodMk continuous_subtype_val)).mul continuous_const
  exact continuousOn_iff_continuous_restrict.2 hcont_sub

lemma abs_T_fun_le {W : ℝ} (hW : 0 < W) (g : L2Icc (-W) W) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |T_fun W g x| ≤ Real.exp W * Real.sqrt (2 * W) * ‖g‖ := by
  have hleW : -W ≤ W := by linarith
  have h1 : |T_fun W g x| ≤ ∫ y, Real.exp W * |(g : ℝ → ℝ) y| ∂(μIcc (-W) W) := by
    calc |T_fun W g x| ≤ ∫ y, |K x y * (g : ℝ → ℝ) y| ∂(μIcc (-W) W) := abs_integral_le_integral_abs
      _ ≤ ∫ y, Real.exp W * |(g : ℝ → ℝ) y| ∂(μIcc (-W) W) := by
          refine integral_mono_ae (integrable_K_mul_g x g).norm
            ((integrable_of_memLp_two (Lp.memLp g)).norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_K_le hx hy) (abs_nonneg _)
  rw [integral_const_mul] at h1
  have h2 := integral_abs_le_sqrt_mul_norm hleW g
  have hsub : W - -W = 2 * W := by ring
  rw [hsub] at h2
  calc |T_fun W g x| ≤ Real.exp W * ∫ y, |(g : ℝ → ℝ) y| ∂(μIcc (-W) W) := h1
    _ ≤ Real.exp W * (Real.sqrt (2 * W) * ‖g‖) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp W * Real.sqrt (2 * W) * ‖g‖ := by ring

lemma abs_Tadj_fun_le {W : ℝ} (hW : 0 < W) (f : L2Icc (-1) 1) {y : ℝ} (hy : y ∈ Icc (-W) W) :
    |Tadj_fun f y| ≤ Real.exp W * Real.sqrt 2 * ‖f‖ := by
  have h1 : |Tadj_fun f y| ≤ ∫ x, Real.exp W * |(f : ℝ → ℝ) x| ∂(μIcc (-1) 1) := by
    calc |Tadj_fun f y| ≤ ∫ x, |K x y * (f : ℝ → ℝ) x| ∂(μIcc (-1) 1) := abs_integral_le_integral_abs
      _ ≤ ∫ x, Real.exp W * |(f : ℝ → ℝ) x| ∂(μIcc (-1) 1) := by
          refine integral_mono_ae (integrable_K_mul_f y f).norm
            ((integrable_of_memLp_two (Lp.memLp f)).norm.const_mul _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_K_le hx hy) (abs_nonneg _)
  rw [integral_const_mul] at h1
  have h2 := integral_abs_le_sqrt_mul_norm (by norm_num : (-1 : ℝ) ≤ 1) f
  have hsub : (1 : ℝ) - -1 = 2 := by ring
  rw [hsub] at h2
  calc |Tadj_fun f y| ≤ Real.exp W * ∫ x, |(f : ℝ → ℝ) x| ∂(μIcc (-1) 1) := h1
    _ ≤ Real.exp W * (Real.sqrt 2 * ‖f‖) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp W * Real.sqrt 2 * ‖f‖ := by ring

lemma norm_toLp_le_of_bound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : MemLp f 2 (μIcc a b))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ Icc a b, |f x| ≤ C) :
    ‖hf.toLp f‖ ≤ Real.sqrt (b - a) * C := by
  have hsq : ‖hf.toLp f‖ ^ 2 ≤ (Real.sqrt (b - a) * C) ^ 2 := by
    rw [norm_sq_L2Icc_eq_integral]
    have hae : (fun x => ((hf.toLp f : ℝ → ℝ) x) ^ 2) =ᵐ[μIcc a b] fun x => (f x) ^ 2 := by
      filter_upwards [MemLp.coeFn_toLp hf] with x hx; rw [hx]
    rw [integral_congr_ae hae]
    have hle : ∫ x, (f x) ^ 2 ∂(μIcc a b) ≤ ∫ _x, C ^ 2 ∂(μIcc a b) := by
      refine integral_mono_ae (hf.integrable_sq) (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have h1 := hbound x hx
      nlinarith [sq_abs (f x), abs_nonneg (f x)]
    rw [integral_const_μIcc hab] at hle
    have hsq_rhs : (Real.sqrt (b - a) * C) ^ 2 = (b - a) * C ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (sub_nonneg.2 hab)]
    linarith
  have hnn1 : 0 ≤ ‖hf.toLp f‖ := norm_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (b - a) * C := by positivity
  nlinarith

def T_lin {W : ℝ} (hW : 0 < W) : L2Icc (-W) W →ₗ[ℝ] L2Icc (-1) 1 where
  toFun g := (memLp_of_continuousOn (continuousOn_T_fun hW g)).toLp (T_fun W g)
  map_add' g₁ g₂ := by
    apply Lp.ext_iff.2
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_T_fun hW (g₁ + g₂))),
      Lp.coeFn_add ((memLp_of_continuousOn (continuousOn_T_fun hW g₁)).toLp (T_fun W g₁))
        ((memLp_of_continuousOn (continuousOn_T_fun hW g₂)).toLp (T_fun W g₂)),
      MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_T_fun hW g₁)),
      MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_T_fun hW g₂))] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, Pi.add_apply, hx3, hx4]
    unfold T_fun
    have hae : (fun y => K x y * ((g₁ + g₂ : L2Icc (-W) W) : ℝ → ℝ) y) =ᵐ[μIcc (-W) W]
        fun y => K x y * (g₁ : ℝ → ℝ) y + K x y * (g₂ : ℝ → ℝ) y := by
      filter_upwards [Lp.coeFn_add g₁ g₂] with y hy
      rw [hy, Pi.add_apply, mul_add]
    rw [integral_congr_ae hae, integral_add (integrable_K_mul_g x g₁) (integrable_K_mul_g x g₂)]
  map_smul' c g := by
    apply Lp.ext_iff.2
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_T_fun hW (c • g))),
      Lp.coeFn_smul c ((memLp_of_continuousOn (continuousOn_T_fun hW g)).toLp (T_fun W g)),
      MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_T_fun hW g))] with x hx1 hx2 hx3
    rw [hx1, RingHom.id_apply, hx2, Pi.smul_apply, hx3, smul_eq_mul]
    unfold T_fun
    have hae : (fun y => K x y * ((c • g : L2Icc (-W) W) : ℝ → ℝ) y) =ᵐ[μIcc (-W) W]
        fun y => c * (K x y * (g : ℝ → ℝ) y) := by
      filter_upwards [Lp.coeFn_smul c g] with y hy
      simp [hy, smul_eq_mul]; ring
    rw [integral_congr_ae hae, integral_const_mul]

def T {W : ℝ} (hW : 0 < W) : L2Icc (-W) W →L[ℝ] L2Icc (-1) 1 :=
  (T_lin hW).mkContinuous (2 * Real.sqrt W * Real.exp W) (fun g => by
    have h1 := norm_toLp_le_of_bound (by norm_num : (-1 : ℝ) ≤ 1)
      (memLp_of_continuousOn (continuousOn_T_fun hW g))
      (C := Real.exp W * Real.sqrt (2 * W) * ‖g‖) (by positivity)
      (fun x hx => abs_T_fun_le hW g hx)
    have heq : Real.sqrt ((1 : ℝ) - -1) * (Real.exp W * Real.sqrt (2 * W) * ‖g‖) =
        2 * Real.sqrt W * Real.exp W * ‖g‖ := by
      have h2 : (1 : ℝ) - -1 = 2 := by ring
      rw [h2, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) W]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 2 * (Real.exp W * (Real.sqrt 2 * Real.sqrt W) * ‖g‖)
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt W * Real.exp W * ‖g‖ := by ring
        _ = 2 * Real.sqrt W * Real.exp W * ‖g‖ := by rw [hsq2]
    exact h1.trans_eq heq)

def Tadj_lin {W : ℝ} (hW : 0 < W) : L2Icc (-1) 1 →ₗ[ℝ] L2Icc (-W) W where
  toFun f := (memLp_of_continuousOn (continuousOn_Tadj_fun hW f)).toLp (Tadj_fun f)
  map_add' f₁ f₂ := by
    apply Lp.ext_iff.2
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_Tadj_fun hW (f₁ + f₂))),
      Lp.coeFn_add ((memLp_of_continuousOn (continuousOn_Tadj_fun hW f₁)).toLp (Tadj_fun f₁))
        ((memLp_of_continuousOn (continuousOn_Tadj_fun hW f₂)).toLp (Tadj_fun f₂)),
      MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_Tadj_fun hW f₁)),
      MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_Tadj_fun hW f₂))] with y hy1 hy2 hy3 hy4
    rw [hy1, hy2, Pi.add_apply, hy3, hy4]
    unfold Tadj_fun
    have hae : (fun x => K x y * ((f₁ + f₂ : L2Icc (-1) 1) : ℝ → ℝ) x) =ᵐ[μIcc (-1) 1]
        fun x => K x y * (f₁ : ℝ → ℝ) x + K x y * (f₂ : ℝ → ℝ) x := by
      filter_upwards [Lp.coeFn_add f₁ f₂] with x hx
      rw [hx, Pi.add_apply, mul_add]
    rw [integral_congr_ae hae, integral_add (integrable_K_mul_f y f₁) (integrable_K_mul_f y f₂)]
  map_smul' c f := by
    apply Lp.ext_iff.2
    filter_upwards [MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_Tadj_fun hW (c • f))),
      Lp.coeFn_smul c ((memLp_of_continuousOn (continuousOn_Tadj_fun hW f)).toLp (Tadj_fun f)),
      MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_Tadj_fun hW f))] with y hy1 hy2 hy3
    rw [hy1, RingHom.id_apply, hy2, Pi.smul_apply, hy3, smul_eq_mul]
    unfold Tadj_fun
    have hae : (fun x => K x y * ((c • f : L2Icc (-1) 1) : ℝ → ℝ) x) =ᵐ[μIcc (-1) 1]
        fun x => c * (K x y * (f : ℝ → ℝ) x) := by
      filter_upwards [Lp.coeFn_smul c f] with x hx
      simp [hx, smul_eq_mul]; ring
    rw [integral_congr_ae hae, integral_const_mul]

def Tadj {W : ℝ} (hW : 0 < W) : L2Icc (-1) 1 →L[ℝ] L2Icc (-W) W :=
  (Tadj_lin hW).mkContinuous (2 * Real.sqrt W * Real.exp W) (fun f => by
    have h1 := norm_toLp_le_of_bound (by linarith : -W ≤ W)
      (memLp_of_continuousOn (continuousOn_Tadj_fun hW f))
      (C := Real.exp W * Real.sqrt 2 * ‖f‖) (by positivity)
      (fun y hy => abs_Tadj_fun_le hW f hy)
    have heq : Real.sqrt (W - -W) * (Real.exp W * Real.sqrt 2 * ‖f‖) =
        2 * Real.sqrt W * Real.exp W * ‖f‖ := by
      have hsub : W - -W = 2 * W := by ring
      rw [hsub, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) W]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      calc Real.sqrt 2 * Real.sqrt W * (Real.exp W * Real.sqrt 2 * ‖f‖)
          = (Real.sqrt 2 * Real.sqrt 2) * Real.sqrt W * Real.exp W * ‖f‖ := by ring
        _ = 2 * Real.sqrt W * Real.exp W * ‖f‖ := by rw [hsq2]
    exact h1.trans_eq heq)

lemma T_coeFn_ae {W : ℝ} (hW : 0 < W) (g : L2Icc (-W) W) :
    ((T hW g : L2Icc (-1) 1) : ℝ → ℝ) =ᵐ[μIcc (-1) 1] T_fun W g :=
  MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_T_fun hW g))

lemma Tadj_coeFn_ae {W : ℝ} (hW : 0 < W) (f : L2Icc (-1) 1) :
    ((Tadj hW f : L2Icc (-W) W) : ℝ → ℝ) =ᵐ[μIcc (-W) W] Tadj_fun f :=
  MemLp.coeFn_toLp (memLp_of_continuousOn (continuousOn_Tadj_fun hW f))

lemma inner_T_eq_inner_Tadj {W : ℝ} (hW : 0 < W) (g : L2Icc (-W) W) (f : L2Icc (-1) 1) :
    inner ℝ (T hW g) f = inner ℝ g (Tadj hW f) := by
  rw [inner_L2Icc_eq_integral, inner_L2Icc_eq_integral]
  have hl : (fun x => ((T hW g : L2Icc (-1) 1) : ℝ → ℝ) x * (f : ℝ → ℝ) x) =ᵐ[μIcc (-1) 1]
      fun x => ∫ y, K x y * (g : ℝ → ℝ) y * (f : ℝ → ℝ) x ∂(μIcc (-W) W) := by
    filter_upwards [T_coeFn_ae hW g] with x hx
    rw [hx, T_fun, ← integral_mul_const]
  have hr : (fun y => (g : ℝ → ℝ) y * ((Tadj hW f : L2Icc (-W) W) : ℝ → ℝ) y) =ᵐ[μIcc (-W) W]
      fun y => ∫ x, K x y * (g : ℝ → ℝ) y * (f : ℝ → ℝ) x ∂(μIcc (-1) 1) := by
    filter_upwards [Tadj_coeFn_ae hW f] with y hy
    rw [hy, Tadj_fun, ← integral_const_mul]
    congr 1; ext x; ring
  rw [integral_congr_ae hl, integral_congr_ae hr]
  have hint_prod : Integrable
      (Function.uncurry fun x y => K x y * (g : ℝ → ℝ) y * (f : ℝ → ℝ) x)
      ((μIcc (-1) 1).prod (μIcc (-W) W)) := by
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp W * (|(f : ℝ → ℝ) p.1| * |(g : ℝ → ℝ) p.2|))
        ((μIcc (-1) 1).prod (μIcc (-W) W)) :=
      ((integrable_of_memLp_two (Lp.memLp f)).norm.mul_prod
        (integrable_of_memLp_two (Lp.memLp g)).norm).const_mul (Real.exp W)
    have haesm : AEStronglyMeasurable
        (Function.uncurry fun x y => K x y * (g : ℝ → ℝ) y * (f : ℝ → ℝ) x)
        ((μIcc (-1) 1).prod (μIcc (-W) W)) := by
      have hK : AEStronglyMeasurable (fun p : ℝ × ℝ => K p.1 p.2)
          ((μIcc (-1) 1).prod (μIcc (-W) W)) := continuous_K.aestronglyMeasurable
      have hg : AEStronglyMeasurable (fun p : ℝ × ℝ => (g : ℝ → ℝ) p.2)
          ((μIcc (-1) 1).prod (μIcc (-W) W)) :=
        (Lp.aestronglyMeasurable g).comp_snd
      have hf : AEStronglyMeasurable (fun p : ℝ × ℝ => (f : ℝ → ℝ) p.1)
          ((μIcc (-1) 1).prod (μIcc (-W) W)) :=
        (Lp.aestronglyMeasurable f).comp_fst
      exact (hK.mul hg).mul hf
    refine hdom.mono' haesm ?_
    have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂((μIcc (-1) 1).prod (μIcc (-W) W)),
        p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2 ∈ Icc (-W) W := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
    filter_upwards [hprod_ae] with p hp
    rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_mul]
    have hK := abs_K_le hp.1 hp.2
    have h1 : |K p.1 p.2| * |(g : ℝ → ℝ) p.2| * |(f : ℝ → ℝ) p.1| ≤
        Real.exp W * |(g : ℝ → ℝ) p.2| * |(f : ℝ → ℝ) p.1| := by
      gcongr
    linarith [show Real.exp W * |(g : ℝ → ℝ) p.2| * |(f : ℝ → ℝ) p.1| =
      Real.exp W * (|(f : ℝ → ℝ) p.1| * |(g : ℝ → ℝ) p.2|) by ring]
  exact MeasureTheory.integral_integral_swap hint_prod

/-! ### Finite-rank Taylor truncations -/

def phi (W : ℝ) (k : ℕ) : L2Icc (-W) W :=
  (memLp_of_continuousOn
    ((continuous_pow k).div Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')).continuousOn).toLp
    (fun y => y ^ k / Real.cosh y)

def psi (k : ℕ) : L2Icc (-1) 1 :=
  (memLp_of_continuousOn (continuous_pow k).continuousOn).toLp (fun x => x ^ k)

def T_trunc (W : ℝ) (n : ℕ) : L2Icc (-W) W →L[ℝ] L2Icc (-1) 1 :=
  ∑ k ∈ Finset.range n,
    (((-1 : ℝ) ^ k / (k.factorial : ℝ)) • (innerSL ℝ (phi W k))).smulRight (psi k)

lemma T_trunc_apply (W : ℝ) (n : ℕ) (g : L2Icc (-W) W) :
    T_trunc W n g =
      ∑ k ∈ Finset.range n, (((-1 : ℝ) ^ k / (k.factorial : ℝ)) * inner ℝ (phi W k) g) • psi k := by
  simp [T_trunc, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

lemma T_trunc_coeFn_ae (W : ℝ) (n : ℕ) (g : L2Icc (-W) W) :
    ((T_trunc W n g : L2Icc (-1) 1) : ℝ → ℝ) =ᵐ[μIcc (-1) 1]
      fun x => ∫ y, P n x y * (g : ℝ → ℝ) y ∂(μIcc (-W) W) := by
  rw [T_trunc_apply]
  have hsum_ae : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      (((∑ k ∈ s, c k • psi k : L2Icc (-1) 1) : ℝ → ℝ)) =ᵐ[μIcc (-1) 1]
        fun x => ∑ k ∈ s, c k * x ^ k := by
    intro s c
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ 2 (μIcc (-1) 1)] with x hx
      simpa using hx
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      have hpsi : (psi a : ℝ → ℝ) =ᵐ[μIcc (-1) 1] fun x => x ^ a := MemLp.coeFn_toLp _
      filter_upwards [Lp.coeFn_add (c a • psi a) (∑ k ∈ s, c k • psi k),
        Lp.coeFn_smul (c a) (psi a), hpsi, ih] with x hx1 hx2 hx3 hx4
      simp only [Finset.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
      rw [hx1, hx2, hx3, hx4]
  filter_upwards [hsum_ae (Finset.range n)
    (fun k => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * inner ℝ (phi W k) g)] with x hx
  rw [hx]
  have hterm : ∀ k : ℕ,
      ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * inner ℝ (phi W k) g * x ^ k =
        ∫ y, ((-(x * y)) ^ k / (k.factorial : ℝ) / Real.cosh y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W) := by
    intro k
    rw [inner_L2Icc_eq_integral]
    have hphi : (fun y => (phi W k : ℝ → ℝ) y * (g : ℝ → ℝ) y) =ᵐ[μIcc (-W) W]
        fun y => (y ^ k / Real.cosh y) * (g : ℝ → ℝ) y := by
      have hphi0 : (phi W k : ℝ → ℝ) =ᵐ[μIcc (-W) W] fun y => y ^ k / Real.cosh y :=
        MemLp.coeFn_toLp _
      filter_upwards [hphi0] with y hy
      rw [hy]
    rw [integral_congr_ae hphi, mul_right_comm, ← integral_const_mul]
    congr 1; ext y
    have hpow : (-(x * y)) ^ k = (-1 : ℝ) ^ k * x ^ k * y ^ k := by
      rw [show -(x * y) = (-1 : ℝ) * x * y by ring, mul_pow, mul_pow]
    rw [hpow]; ring
  have hint_term : ∀ k ∈ Finset.range n,
      Integrable (fun y => ((-(x * y)) ^ k / (k.factorial : ℝ) / Real.cosh y) * (g : ℝ → ℝ) y)
        (μIcc (-W) W) := by
    intro k _
    have hc : Continuous (fun y => (-(x * y)) ^ k / (k.factorial : ℝ) / Real.cosh y) :=
      (((continuous_const.mul continuous_id).neg.pow k).div_const _).div
        Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')
    exact (memLp_of_continuousOn hc.continuousOn).integrable_mul (Lp.memLp g)
  calc ∑ k ∈ Finset.range n, ((-1 : ℝ) ^ k / (k.factorial : ℝ)) * inner ℝ (phi W k) g * x ^ k
      = ∑ k ∈ Finset.range n,
          ∫ y, ((-(x * y)) ^ k / (k.factorial : ℝ) / Real.cosh y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W) := by
        refine Finset.sum_congr rfl (fun k _ => hterm k)
    _ = ∫ y, ∑ k ∈ Finset.range n,
          ((-(x * y)) ^ k / (k.factorial : ℝ) / Real.cosh y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W) :=
        (integral_finset_sum _ hint_term).symm
    _ = ∫ y, P n x y * (g : ℝ → ℝ) y ∂(μIcc (-W) W) := by
        congr 1; ext y
        unfold P
        rw [Finset.sum_div, Finset.sum_mul]

lemma norm_T_sub_T_trunc_le {W : ℝ} (hW : 0 < W) (n : ℕ) (g : L2Icc (-W) W) :
    ‖T hW g - T_trunc W n g‖ ≤
      (2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ)) * ‖g‖ := by
  let C : ℝ := W ^ n * Real.exp W / (n.factorial : ℝ)
  have hC_nn : 0 ≤ C := by positivity
  have hdiff_ae : ((T hW g - T_trunc W n g : L2Icc (-1) 1) : ℝ → ℝ) =ᵐ[μIcc (-1) 1]
      fun x => ∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W) := by
    filter_upwards [Lp.coeFn_sub (T hW g) (T_trunc W n g), T_coeFn_ae hW g,
      T_trunc_coeFn_ae W n g] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3, T_fun]
    have hintP : Integrable (fun y => P n x y * (g : ℝ → ℝ) y) (μIcc (-W) W) := by
      have hc : Continuous (fun y => P n x y) := by
        unfold P
        refine (continuous_finset_sum _ fun k _ =>
          ((continuous_const.mul continuous_id).neg.pow k).div_const _).div
          Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')
      exact (memLp_of_continuousOn hc.continuousOn).integrable_mul (Lp.memLp g)
    rw [← integral_sub (integrable_K_mul_g x g) hintP]
    congr 1; ext y; ring
  have hpt : ∀ x ∈ Icc (-1 : ℝ) 1,
      |∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)| ≤
        C * Real.sqrt (2 * W) * ‖g‖ := by
    intro x hx
    have hintP : Integrable (fun y => P n x y * (g : ℝ → ℝ) y) (μIcc (-W) W) := by
      have hc : Continuous (fun y => P n x y) := by
        unfold P
        refine (continuous_finset_sum _ fun k _ =>
          ((continuous_const.mul continuous_id).neg.pow k).div_const _).div
          Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')
      exact (memLp_of_continuousOn hc.continuousOn).integrable_mul (Lp.memLp g)
    have hint_diff : Integrable (fun y => (K x y - P n x y) * (g : ℝ → ℝ) y) (μIcc (-W) W) :=
      ((integrable_K_mul_g x g).sub hintP).congr (Filter.Eventually.of_forall fun y => by simp [Pi.sub_apply]; ring)
    have h1 : |∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)| ≤
        ∫ y, C * |(g : ℝ → ℝ) y| ∂(μIcc (-W) W) := by
      calc |∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)|
          ≤ ∫ y, |(K x y - P n x y) * (g : ℝ → ℝ) y| ∂(μIcc (-W) W) := abs_integral_le_integral_abs
        _ ≤ ∫ y, C * |(g : ℝ → ℝ) y| ∂(μIcc (-W) W) := by
            refine integral_mono_ae hint_diff.norm
              ((integrable_of_memLp_two (Lp.memLp g)).norm.const_mul C) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (abs_K_sub_P_le_unif hW.le hx hy n) (abs_nonneg _)
    rw [integral_const_mul] at h1
    have h2 := integral_abs_le_sqrt_mul_norm (by linarith : -W ≤ W) g
    have hsub : W - -W = 2 * W := by ring
    rw [hsub] at h2
    calc |∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)|
        ≤ C * ∫ y, |(g : ℝ → ℝ) y| ∂(μIcc (-W) W) := h1
      _ ≤ C * (Real.sqrt (2 * W) * ‖g‖) := mul_le_mul_of_nonneg_left h2 hC_nn
      _ = C * Real.sqrt (2 * W) * ‖g‖ := by ring
  have hsq : ‖T hW g - T_trunc W n g‖ ^ 2 ≤
      ((2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ)) * ‖g‖) ^ 2 := by
    rw [norm_sq_L2Icc_eq_integral]
    have hsq_ae : (fun x => (((T hW g - T_trunc W n g : L2Icc (-1) 1) : ℝ → ℝ) x) ^ 2) =ᵐ[μIcc (-1) 1]
        fun x => (∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)) ^ 2 := by
      filter_upwards [hdiff_ae] with x hx; rw [hx]
    rw [integral_congr_ae hsq_ae]
    have hint_sq : Integrable
        (fun x => (∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)) ^ 2)
        (μIcc (-1) 1) :=
      (Lp.memLp (T hW g - T_trunc W n g)).integrable_sq.congr hsq_ae
    have hle : ∫ x, (∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)) ^ 2 ∂(μIcc (-1) 1) ≤
        ∫ _x, (C * Real.sqrt (2 * W) * ‖g‖) ^ 2 ∂(μIcc (-1) 1) := by
      refine integral_mono_ae hint_sq (integrable_const _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      have h1 := hpt x hx
      have hnn : 0 ≤ C * Real.sqrt (2 * W) * ‖g‖ := by positivity
      nlinarith [sq_abs (∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)),
        abs_nonneg (∫ y, (K x y - P n x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W))]
    rw [integral_const_μIcc (by norm_num : (-1 : ℝ) ≤ 1)] at hle
    have heq : ((1 : ℝ) - -1) * (C * Real.sqrt (2 * W) * ‖g‖) ^ 2 =
        ((2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ)) * ‖g‖) ^ 2 := by
      have hsq2W : Real.sqrt (2 * W) ^ 2 = 2 * W := Real.sq_sqrt (by positivity)
      have hsqW : Real.sqrt W ^ 2 = W := Real.sq_sqrt hW.le
      dsimp only [C]
      calc ((1 : ℝ) - -1) * (W ^ n * Real.exp W / (n.factorial : ℝ) * Real.sqrt (2 * W) * ‖g‖) ^ 2
          = 2 * ((W ^ n * Real.exp W / (n.factorial : ℝ)) ^ 2 * Real.sqrt (2 * W) ^ 2 * ‖g‖ ^ 2) := by ring
        _ = 2 * ((W ^ n * Real.exp W / (n.factorial : ℝ)) ^ 2 * (2 * W) * ‖g‖ ^ 2) := by rw [hsq2W]
        _ = 4 * Real.sqrt W ^ 2 * (W ^ n * Real.exp W / (n.factorial : ℝ)) ^ 2 * ‖g‖ ^ 2 := by rw [hsqW]; ring
        _ = ((2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ)) * ‖g‖) ^ 2 := by ring
    linarith
  have hnn1 : 0 ≤ ‖T hW g - T_trunc W n g‖ := norm_nonneg _
  have hnn2 : 0 ≤ (2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ)) * ‖g‖ := by positivity
  nlinarith

lemma T_injective {W : ℝ} (hW : 0 < W) : Function.Injective (T hW) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hTae : T_fun W g =ᵐ[μIcc (-1) 1] 0 := by
    have h1 := T_coeFn_ae hW g
    rw [hg] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℝ 2 (μIcc (-1) 1))
  have hTall : ∀ x ∈ Icc (-1 : ℝ) 1, T_fun W g x = 0 :=
    eqOn_zero_of_continuousOn_ae_zero (by norm_num : (-1 : ℝ) < 1) (continuousOn_T_fun hW g) hTae
  let a : ℕ → ℝ := fun k => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
    ∫ y, y ^ k * ((g : ℝ → ℝ) y / Real.cosh y) ∂(μIcc (-W) W)
  have ha_zero : ∀ k : ℕ, a k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_contra hak
      let M : ℝ := W ^ (k + 1) * Real.exp W / ((k + 1).factorial : ℝ) *
        ∫ y, |(g : ℝ → ℝ) y| ∂(μIcc (-W) W)
      have hM_nn : 0 ≤ M := by
        have : 0 ≤ ∫ y, |(g : ℝ → ℝ) y| ∂(μIcc (-W) W) := integral_nonneg (fun _ => abs_nonneg _)
        positivity
      let x : ℝ := min 1 (|a k| / (2 * (M + 1)))
      have hx_pos : 0 < x := by
        simp only [x, lt_min_iff]
        exact ⟨zero_lt_one, div_pos (abs_pos.2 hak) (by linarith)⟩
      have hx_mem : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, min_le_left _ _⟩
      have hP_eq : ∫ y, P (k + 1) x y * (g : ℝ → ℝ) y ∂(μIcc (-W) W) = a k * x ^ k := by
        have hint_term : ∀ j ∈ Finset.range (k + 1),
            Integrable (fun y => ((-(x * y)) ^ j / (j.factorial : ℝ) / Real.cosh y) * (g : ℝ → ℝ) y)
              (μIcc (-W) W) := by
          intro j _
          have hc : Continuous (fun y => (-(x * y)) ^ j / (j.factorial : ℝ) / Real.cosh y) :=
            (((continuous_const.mul continuous_id).neg.pow j).div_const _).div
              Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')
          exact (memLp_of_continuousOn hc.continuousOn).integrable_mul (Lp.memLp g)
        have h1 : ∫ y, P (k + 1) x y * (g : ℝ → ℝ) y ∂(μIcc (-W) W) =
            ∑ j ∈ Finset.range (k + 1), a j * x ^ j := by
          have hrew : (fun y => P (k + 1) x y * (g : ℝ → ℝ) y) =
              fun y => ∑ j ∈ Finset.range (k + 1),
                ((-(x * y)) ^ j / (j.factorial : ℝ) / Real.cosh y) * (g : ℝ → ℝ) y := by
            ext y; unfold P; rw [Finset.sum_div, Finset.sum_mul]
          rw [hrew, integral_finset_sum _ hint_term]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [a]
          rw [mul_right_comm, ← integral_const_mul]
          congr 1; ext y
          have hpow : (-(x * y)) ^ j = (-1 : ℝ) ^ j * x ^ j * y ^ j := by
            rw [show -(x * y) = (-1 : ℝ) * x * y by ring, mul_pow, mul_pow]
          rw [hpow]; ring
        rw [h1, Finset.sum_range_succ]
        have hsum0 : ∑ j ∈ Finset.range k, a j * x ^ j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [ih j (Finset.mem_range.1 hj), zero_mul]
        rw [hsum0, zero_add]
      have hdiff_le : |a k * x ^ k| ≤ x ^ (k + 1) * M := by
        have h0 := hTall x hx_mem
        have heq : |a k * x ^ k| = |∫ y, (K x y - P (k + 1) x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)| := by
          have hintP : Integrable (fun y => P (k + 1) x y * (g : ℝ → ℝ) y) (μIcc (-W) W) := by
            have hc : Continuous (fun y => P (k + 1) x y) := by
              unfold P
              refine (continuous_finset_sum _ fun j _ =>
                ((continuous_const.mul continuous_id).neg.pow j).div_const _).div
                Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')
            exact (memLp_of_continuousOn hc.continuousOn).integrable_mul (Lp.memLp g)
          have hsub : ∫ y, (K x y - P (k + 1) x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W) =
              T_fun W g x - ∫ y, P (k + 1) x y * (g : ℝ → ℝ) y ∂(μIcc (-W) W) := by
            have hr : (fun y => (K x y - P (k + 1) x y) * (g : ℝ → ℝ) y) =
                fun y => K x y * (g : ℝ → ℝ) y - P (k + 1) x y * (g : ℝ → ℝ) y := by ext y; ring
            rw [hr, integral_sub (integrable_K_mul_g x g) hintP, T_fun]
          rw [hsub, h0, hP_eq, zero_sub, abs_neg]
        rw [heq]
        have hintP : Integrable (fun y => P (k + 1) x y * (g : ℝ → ℝ) y) (μIcc (-W) W) := by
          have hc : Continuous (fun y => P (k + 1) x y) := by
            unfold P
            refine (continuous_finset_sum _ fun j _ =>
              ((continuous_const.mul continuous_id).neg.pow j).div_const _).div
              Real.continuous_cosh (fun y => (Real.cosh_pos y).ne')
          exact (memLp_of_continuousOn hc.continuousOn).integrable_mul (Lp.memLp g)
        have hint_diff : Integrable (fun y => (K x y - P (k + 1) x y) * (g : ℝ → ℝ) y) (μIcc (-W) W) :=
          ((integrable_K_mul_g x g).sub hintP).congr (Filter.Eventually.of_forall fun y => by simp [Pi.sub_apply]; ring)
        calc |∫ y, (K x y - P (k + 1) x y) * (g : ℝ → ℝ) y ∂(μIcc (-W) W)|
            ≤ ∫ y, |(K x y - P (k + 1) x y) * (g : ℝ → ℝ) y| ∂(μIcc (-W) W) := abs_integral_le_integral_abs
          _ ≤ ∫ y, (x ^ (k + 1) * W ^ (k + 1) * Real.exp W / ((k + 1).factorial : ℝ)) *
                |(g : ℝ → ℝ) y| ∂(μIcc (-W) W) := by
              refine integral_mono_ae hint_diff.norm
                ((integrable_of_memLp_two (Lp.memLp g)).norm.const_mul _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
              rw [abs_mul]
              have hb := abs_K_sub_P_le hW.le hx_mem hy (k + 1)
              rw [abs_of_pos hx_pos] at hb
              exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
          _ = x ^ (k + 1) * M := by
              rw [integral_const_mul]; dsimp only [M]; ring
      rw [abs_mul, abs_of_pos (pow_pos hx_pos k), pow_succ] at hdiff_le
      have hcancel : |a k| ≤ x * M := by
        have hpk : 0 < x ^ k := pow_pos hx_pos k
        nlinarith
      have hlt : x * M < |a k| := by
        have hx_le : x ≤ |a k| / (2 * (M + 1)) := min_le_right _ _
        have h1 : x * M ≤ (|a k| / (2 * (M + 1))) * M :=
          mul_le_mul_of_nonneg_right hx_le hM_nn
        have h2 : (|a k| / (2 * (M + 1))) * M < |a k| := by
          have hpos_ak : 0 < |a k| := abs_pos.2 hak
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      linarith
  have hmom : ∀ k : ℕ, ∫ y, y ^ k * ((g : ℝ → ℝ) y / Real.cosh y) ∂(μIcc (-W) W) = 0 := by
    intro k
    have hk := ha_zero k
    dsimp only [a] at hk
    have hcoeff : ((-1 : ℝ) ^ k / (k.factorial : ℝ)) ≠ 0 := by
      exact div_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
    exact (mul_eq_zero.1 hk).resolve_left hcoeff
  have hh_mem : MemLp (fun y => (g : ℝ → ℝ) y / Real.cosh y) 2 (μIcc (-W) W) := by
    refine (Lp.memLp g).mono ?_ ?_
    · have hinv : Continuous (fun y : ℝ => (Real.cosh y)⁻¹) :=
        Real.continuous_cosh.inv₀ (fun y => (Real.cosh_pos y).ne')
      exact ((Lp.aestronglyMeasurable g).mul hinv.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun y => by simp [Pi.mul_apply, div_eq_mul_inv])
    · filter_upwards with y
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (Real.cosh_pos y)]
      exact div_le_self (abs_nonneg _) (Real.one_le_cosh y)
  have hh_zero : (fun y => (g : ℝ → ℝ) y / Real.cosh y) =ᵐ[μIcc (-W) W] 0 :=
    ae_eq_zero_of_integral_pow_mul_eq_zero (by linarith : -W < W) hh_mem hmom
  have hg_zero : (g : ℝ → ℝ) =ᵐ[μIcc (-W) W] 0 := by
    filter_upwards [hh_zero] with y hy
    simp only [Pi.zero_apply] at hy ⊢
    exact (div_eq_zero_iff.1 hy).resolve_right (Real.cosh_pos y).ne'
  exact Lp.ext_iff.2 (hg_zero.trans (Lp.coeFn_zero ℝ 2 (μIcc (-W) W)).symm)

lemma Tadj_injective {W : ℝ} (hW : 0 < W) : Function.Injective (Tadj hW) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hTae : Tadj_fun f =ᵐ[μIcc (-W) W] 0 := by
    have h1 := Tadj_coeFn_ae hW f
    rw [hf] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℝ 2 (μIcc (-W) W))
  have hTall : ∀ y ∈ Icc (-W) W, Tadj_fun f y = 0 :=
    eqOn_zero_of_continuousOn_ae_zero (by linarith : -W < W) (continuousOn_Tadj_fun hW f) hTae
  have hEall : ∀ y ∈ Icc (-W) W, ∫ x, Real.exp (-(x * y)) * (f : ℝ → ℝ) x ∂(μIcc (-1) 1) = 0 := by
    intro y hy
    have h0 := hTall y hy
    unfold Tadj_fun K at h0
    have hr : (fun x => Real.exp (-(x * y)) / Real.cosh y * (f : ℝ → ℝ) x) =
        fun x => (Real.cosh y)⁻¹ * (Real.exp (-(x * y)) * (f : ℝ → ℝ) x) := by
      ext x; ring
    rw [hr, integral_const_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (Real.cosh_pos y).ne')
  let b : ℕ → ℝ := fun k => ((-1 : ℝ) ^ k / (k.factorial : ℝ)) *
    ∫ x, x ^ k * (f : ℝ → ℝ) x ∂(μIcc (-1) 1)
  have hb_zero : ∀ k : ℕ, b k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_contra hbk
      let M : ℝ := Real.exp W / ((k + 1).factorial : ℝ) *
        ∫ x, |(f : ℝ → ℝ) x| ∂(μIcc (-1) 1)
      have hM_nn : 0 ≤ M := by
        have : 0 ≤ ∫ x, |(f : ℝ → ℝ) x| ∂(μIcc (-1) 1) := integral_nonneg (fun _ => abs_nonneg _)
        positivity
      let y : ℝ := min W (|b k| / (2 * (M + 1)))
      have hy_pos : 0 < y := by
        simp only [y, lt_min_iff]
        exact ⟨hW, div_pos (abs_pos.2 hbk) (by linarith)⟩
      have hy_mem : y ∈ Icc (-W) W := ⟨by linarith, min_le_left _ _⟩
      let Q : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (k + 1), (-(x * y)) ^ j / (j.factorial : ℝ)
      have hQ_cont : Continuous Q :=
        continuous_finset_sum _ fun j _ => ((continuous_id.mul continuous_const).neg.pow j).div_const _
      have hintQ : Integrable (fun x => Q x * (f : ℝ → ℝ) x) (μIcc (-1) 1) :=
        (memLp_of_continuousOn hQ_cont.continuousOn).integrable_mul (Lp.memLp f)
      have hintE : Integrable (fun x => Real.exp (-(x * y)) * (f : ℝ → ℝ) x) (μIcc (-1) 1) :=
        (memLp_of_continuousOn
          (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg).continuousOn).integrable_mul
          (Lp.memLp f)
      have hQ_eq : ∫ x, Q x * (f : ℝ → ℝ) x ∂(μIcc (-1) 1) = b k * y ^ k := by
        have hint_term : ∀ j ∈ Finset.range (k + 1),
            Integrable (fun x => ((-(x * y)) ^ j / (j.factorial : ℝ)) * (f : ℝ → ℝ) x) (μIcc (-1) 1) := by
          intro j _
          exact (memLp_of_continuousOn
            ((((continuous_id.mul continuous_const).neg.pow j).div_const _).continuousOn)).integrable_mul
            (Lp.memLp f)
        have h1 : ∫ x, Q x * (f : ℝ → ℝ) x ∂(μIcc (-1) 1) =
            ∑ j ∈ Finset.range (k + 1), b j * y ^ j := by
          have hrew : (fun x => Q x * (f : ℝ → ℝ) x) =
              fun x => ∑ j ∈ Finset.range (k + 1),
                ((-(x * y)) ^ j / (j.factorial : ℝ)) * (f : ℝ → ℝ) x := by
            ext x; dsimp only [Q]; rw [Finset.sum_mul]
          rw [hrew, integral_finset_sum _ hint_term]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [b]
          rw [mul_right_comm, ← integral_const_mul]
          congr 1; ext x
          have hpow : (-(x * y)) ^ j = (-1 : ℝ) ^ j * y ^ j * x ^ j := by
            rw [show -(x * y) = (-1 : ℝ) * y * x by ring, mul_pow, mul_pow]
          rw [hpow]; ring
        rw [h1, Finset.sum_range_succ]
        have hsum0 : ∑ j ∈ Finset.range k, b j * y ^ j = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [ih j (Finset.mem_range.1 hj), zero_mul]
        rw [hsum0, zero_add]
      have hdiff_le : |b k * y ^ k| ≤ y ^ (k + 1) * M := by
        have h0 := hEall y hy_mem
        have hint_diff : Integrable (fun x => (Real.exp (-(x * y)) - Q x) * (f : ℝ → ℝ) x) (μIcc (-1) 1) :=
          (hintE.sub hintQ).congr (Filter.Eventually.of_forall fun x => by simp [Pi.sub_apply]; ring)
        have heq : |b k * y ^ k| =
            |∫ x, (Real.exp (-(x * y)) - Q x) * (f : ℝ → ℝ) x ∂(μIcc (-1) 1)| := by
          have hsub : ∫ x, (Real.exp (-(x * y)) - Q x) * (f : ℝ → ℝ) x ∂(μIcc (-1) 1) =
              (∫ x, Real.exp (-(x * y)) * (f : ℝ → ℝ) x ∂(μIcc (-1) 1)) -
                ∫ x, Q x * (f : ℝ → ℝ) x ∂(μIcc (-1) 1) := by
            have hr : (fun x => (Real.exp (-(x * y)) - Q x) * (f : ℝ → ℝ) x) =
                fun x => Real.exp (-(x * y)) * (f : ℝ → ℝ) x - Q x * (f : ℝ → ℝ) x := by ext x; ring
            rw [hr, integral_sub hintE hintQ]
          rw [hsub, h0, hQ_eq, zero_sub, abs_neg]
        rw [heq]
        calc |∫ x, (Real.exp (-(x * y)) - Q x) * (f : ℝ → ℝ) x ∂(μIcc (-1) 1)|
            ≤ ∫ x, |(Real.exp (-(x * y)) - Q x) * (f : ℝ → ℝ) x| ∂(μIcc (-1) 1) := abs_integral_le_integral_abs
          _ ≤ ∫ x, (y ^ (k + 1) * Real.exp W / ((k + 1).factorial : ℝ)) *
                |(f : ℝ → ℝ) x| ∂(μIcc (-1) 1) := by
              refine integral_mono_ae hint_diff.norm
                ((integrable_of_memLp_two (Lp.memLp f)).norm.const_mul _) ?_
              filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
              rw [abs_mul]
              have hb := exp_sub_sum_le (-(x * y)) (k + 1)
              rw [abs_neg, abs_mul, abs_of_pos hy_pos] at hb
              have hx' : |x| ≤ 1 := abs_le.2 hx
              have hxy : |x| * y ≤ W := by nlinarith [hy_mem.2, abs_nonneg x]
              have hpow : (|x| * y) ^ (k + 1) ≤ y ^ (k + 1) := by
                rw [mul_pow]
                have := pow_le_one₀ (abs_nonneg x) hx' (n := k + 1)
                nlinarith [pow_nonneg hy_pos.le (k + 1)]
              have hexp : Real.exp (|x| * y) ≤ Real.exp W := Real.exp_le_exp.2 hxy
              have h3 : |Real.exp (-(x * y)) - Q x| ≤
                  y ^ (k + 1) * Real.exp W / ((k + 1).factorial : ℝ) := by
                refine hb.trans (div_le_div_of_nonneg_right ?_ (by positivity))
                exact mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
              exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
          _ = y ^ (k + 1) * M := by
              rw [integral_const_mul]; dsimp only [M]; ring
      rw [abs_mul, abs_of_pos (pow_pos hy_pos k), pow_succ] at hdiff_le
      have hcancel : |b k| ≤ y * M := by
        have hpk : 0 < y ^ k := pow_pos hy_pos k
        nlinarith
      have hlt : y * M < |b k| := by
        have hy_le : y ≤ |b k| / (2 * (M + 1)) := min_le_right _ _
        have h1 : y * M ≤ (|b k| / (2 * (M + 1))) * M :=
          mul_le_mul_of_nonneg_right hy_le hM_nn
        have h2 : (|b k| / (2 * (M + 1))) * M < |b k| := by
          have hpos_bk : 0 < |b k| := abs_pos.2 hbk
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      linarith
  have hmom : ∀ k : ℕ, ∫ x, x ^ k * (f : ℝ → ℝ) x ∂(μIcc (-1) 1) = 0 := by
    intro k
    have hk := hb_zero k
    dsimp only [b] at hk
    have hcoeff : ((-1 : ℝ) ^ k / (k.factorial : ℝ)) ≠ 0 :=
      div_ne_zero (pow_ne_zero k (by norm_num)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
    exact (mul_eq_zero.1 hk).resolve_left hcoeff
  have hf_zero : (f : ℝ → ℝ) =ᵐ[μIcc (-1) 1] 0 :=
    ae_eq_zero_of_integral_pow_mul_eq_zero (by norm_num : (-1 : ℝ) < 1) (Lp.memLp f) hmom
  exact Lp.ext_iff.2 (hf_zero.trans (Lp.coeFn_zero ℝ 2 (μIcc (-1) 1)).symm)

/-! ### Section 4: Infinite-dimensionality, Compact Rayleigh Maximization, Spectral Sequence -/

def monoW (W : ℝ) (k : ℕ) : L2Icc (-W) W :=
  (memLp_of_continuousOn (continuous_pow k).continuousOn).toLp (fun y => y ^ k)

lemma exists_ne_zero_ker_fin {n : ℕ} (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ)) :
    ∃ c : Fin (n + 1) → ℝ, c ≠ 0 ∧ L c = 0 := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hne
    exact h c hne hc
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_pi] at hle

lemma exists_ne_zero_orth {W : ℝ} (hW : 0 < W) (n : ℕ) (v : Fin n → L2Icc (-W) W) :
    ∃ w : L2Icc (-W) W, w ≠ 0 ∧ ∀ i : Fin n, inner ℝ (v i) w = 0 := by
  let S : (Fin (n + 1) → ℝ) →ₗ[ℝ] L2Icc (-W) W :=
    { toFun := fun c => ∑ k : Fin (n + 1), c k • monoW W k.1
      map_add' := fun c₁ c₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c i => inner ℝ (v i) (S c)
      map_add' := fun c₁ c₂ => by ext i; simp [inner_add_right]
      map_smul' := fun r c => by ext i; simp [inner_smul_right] }
  obtain ⟨c, hc_ne, hLc⟩ := exists_ne_zero_ker_fin L
  refine ⟨S c, ?_, fun i => congr_fun hLc i⟩
  intro hSc
  -- Show S c = 0 implies the polynomial ∑ c_k X^k vanishes on Icc (-W) W, hence c = 0
  let p : Polynomial ℝ := ∑ k : Fin (n + 1), Polynomial.monomial k.1 (c k)
  have hp_ae : (fun y => p.eval y) =ᵐ[μIcc (-W) W] ((S c : L2Icc (-W) W) : ℝ → ℝ) := by
    have hsum_ae : ∀ (s : Finset (Fin (n + 1))),
        (((∑ k ∈ s, c k • monoW W k.1 : L2Icc (-W) W) : ℝ → ℝ)) =ᵐ[μIcc (-W) W]
          fun y => ∑ k ∈ s, c k * y ^ k.1 := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        rw [Finset.sum_empty]
        filter_upwards [Lp.coeFn_zero ℝ 2 (μIcc (-W) W)] with y hy
        simpa using hy
      | cons a s ha ih =>
        rw [Finset.sum_cons]
        have hmono : (monoW W a.1 : ℝ → ℝ) =ᵐ[μIcc (-W) W] fun y => y ^ a.1 := MemLp.coeFn_toLp _
        filter_upwards [Lp.coeFn_add (c a • monoW W a.1) (∑ k ∈ s, c k • monoW W k.1),
          Lp.coeFn_smul (c a) (monoW W a.1), hmono, ih] with y hy1 hy2 hy3 hy4
        simp only [Finset.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
        rw [hy1, hy2, hy3, hy4]
    filter_upwards [hsum_ae Finset.univ] with y hy
    change Polynomial.eval y p = ((∑ k : Fin (n + 1), c k • monoW W k.1 : L2Icc (-W) W) : ℝ → ℝ) y
    rw [hy]
    simp [p, Polynomial.eval_finset_sum, Polynomial.eval_monomial]
  have hp_zero_ae : (fun y => p.eval y) =ᵐ[μIcc (-W) W] 0 := by
    refine hp_ae.trans ?_
    rw [hSc]
    exact Lp.coeFn_zero ℝ 2 (μIcc (-W) W)
  have hp_all : ∀ y ∈ Icc (-W) W, p.eval y = 0 :=
    eqOn_zero_of_continuousOn_ae_zero (by linarith : -W < W) p.continuous.continuousOn hp_zero_ae
  have hinf : {y : ℝ | p.IsRoot y}.Infinite :=
    (Set.Icc_infinite (by linarith : -W < W)).mono (fun y hy => hp_all y hy)
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p hinf
  apply hc_ne
  ext k
  have hk : p.coeff k.1 = 0 := by rw [hp0, Polynomial.coeff_zero]
  simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial] at hk
  rw [Finset.sum_eq_single k] at hk
  · simpa using hk
  · intro j _ hjk
    have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
    simp [hne]
  · intro hkmem; exact absurd (Finset.mem_univ k) hkmem

lemma exists_weak_cluster_point {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {u : ℕ → E} (hu : ∀ k : ℕ, ‖u k‖ ≤ 1) :
    ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ (m : ℕ) (z : Fin m → E) (ε : ℝ), 0 < ε → ∀ N : ℕ,
      ∃ k ≥ N, ∀ j : Fin m, |inner ℝ (z j) (u k - w)| < ε := by
  let Φ := InnerProductSpace.toDual ℝ E
  let seqW : ℕ → WeakDual ℝ E := fun k => WeakDual.toStrongDual.symm (Φ (u k))
  let B : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) 1
  have hB_compact : IsCompact B := WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  have hseq_in_B : ∀ k : ℕ, seqW k ∈ B := by
    intro k
    change WeakDual.toStrongDual (seqW k) ∈ Metric.closedBall (0 : StrongDual ℝ E) 1
    simp only [seqW, Metric.mem_closedBall, dist_zero_right, LinearEquiv.apply_symm_apply]
    rw [LinearIsometryEquiv.norm_map]
    exact hu k
  have hle_B : Filter.map seqW atTop ≤ Filter.principal B :=
    Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall hseq_in_B))
  obtain ⟨ξ, hξ_mem, hξ_cluster⟩ := hB_compact.exists_clusterPt hle_B
  let w : E := Φ.symm (WeakDual.toStrongDual ξ)
  have hw_norm_le : ‖w‖ ≤ 1 := by
    have h1 : ‖WeakDual.toStrongDual ξ‖ ≤ 1 := by
      simpa [B, Metric.mem_closedBall, dist_zero_right] using hξ_mem
    simpa [w, LinearIsometryEquiv.norm_map] using h1
  have hξ_apply : ∀ z : E, ξ z = inner ℝ w z := by
    intro z
    have h1 : ξ z = (WeakDual.toStrongDual ξ) z := rfl
    have h2 : WeakDual.toStrongDual ξ = Φ w := by simp [w]
    rw [h1, h2]
    exact InnerProductSpace.toDual_apply_apply
  have hseqW_apply : ∀ (k : ℕ) (z : E), seqW k z = inner ℝ (u k) z := by
    intro k z
    change (Φ (u k)) z = inner ℝ (u k) z
    exact InnerProductSpace.toDual_apply_apply
  refine ⟨w, hw_norm_le, ?_⟩
  intro m z ε hε N
  let U : Set (WeakDual ℝ E) := ⋂ j : Fin m, {η | |η (z j) - ξ (z j)| < ε}
  have hU_open : IsOpen U := by
    refine isOpen_iInter_of_finite fun j => ?_
    exact isOpen_lt ((WeakDual.eval_continuous (z j)).sub continuous_const).abs continuous_const
  have hξU : ξ ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_setOf_eq, sub_self, abs_zero]
    exact fun _ => hε
  have hfreq := (clusterPt_iff_frequently.1 hξ_cluster) U (hU_open.mem_nhds hξU)
  rw [Filter.frequently_map] at hfreq
  obtain ⟨k, hk_ge, hk_U⟩ := (Filter.frequently_atTop.1 hfreq) N
  refine ⟨k, hk_ge, fun j => ?_⟩
  have hmem := Set.mem_iInter.1 hk_U j
  simp only [Set.mem_setOf_eq, hseqW_apply, hξ_apply] at hmem
  rwa [real_inner_comm (u k - w) (z j), inner_sub_left]

lemma exists_rayleigh_maximizer {W : ℝ} (hW : 0 < W) (n : ℕ) (v : Fin n → L2Icc (-W) W) :
    ∃ w : L2Icc (-W) W,
      ‖w‖ = 1 ∧
      (∀ i : Fin n, inner ℝ (v i) w = 0) ∧
      0 < ‖T hW w‖ ^ 2 ∧
      ∀ u : L2Icc (-W) W, (∀ i : Fin n, inner ℝ (v i) u = 0) →
        ‖T hW u‖ ^ 2 ≤ ‖T hW w‖ ^ 2 * ‖u‖ ^ 2 := by
  let S : Set (L2Icc (-W) W) := {u | ‖u‖ ≤ 1 ∧ ∀ i : Fin n, inner ℝ (v i) u = 0}
  obtain ⟨w0, hw0_ne, hw0_orth⟩ := exists_ne_zero_orth hW n v
  let w0u : L2Icc (-W) W := ‖w0‖⁻¹ • w0
  have hw0u_norm : ‖w0u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hw0_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0_ne)]
  have hw0u_mem : w0u ∈ S := by
    refine ⟨hw0u_norm.le, fun i => ?_⟩
    rw [inner_smul_right, hw0_orth i, mul_zero]
  let vals : Set ℝ := (fun u => ‖T hW u‖) '' S
  have hvals_ne : vals.Nonempty := ⟨‖T hW w0u‖, w0u, hw0u_mem, rfl⟩
  have hvals_bdd : BddAbove vals := by
    refine ⟨‖T hW‖, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    calc ‖T hW u‖ ≤ ‖T hW‖ * ‖u‖ := ContinuousLinearMap.le_opNorm (T hW) u
      _ ≤ ‖T hW‖ * 1 := mul_le_mul_of_nonneg_left hu.1 (norm_nonneg _)
      _ = ‖T hW‖ := mul_one _
  let M : ℝ := sSup vals
  have hM_pos : 0 < M := by
    have hTw0 : 0 < ‖T hW w0u‖ := by
      refine norm_pos_iff.2 ?_
      intro h0
      have hzero : w0u = 0 := T_injective hW (by rw [h0, map_zero])
      rw [hzero, norm_zero] at hw0u_norm
      norm_num at hw0u_norm
    exact lt_of_lt_of_le hTw0 (le_csSup hvals_bdd ⟨w0u, hw0u_mem, rfl⟩)
  have hseq : ∀ k : ℕ, ∃ u ∈ S, M - 1 / ((k : ℝ) + 1) < ‖T hW u‖ := by
    intro k
    have hlt : M - 1 / ((k : ℝ) + 1) < M := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨y, ⟨u, hu, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hvals_ne hlt
    exact ⟨u, hu, hy⟩
  choose u hu_mem hu_gt using hseq
  obtain ⟨w, hw_norm_le, hw_cluster⟩ := exists_weak_cluster_point (fun k => (hu_mem k).1)
  have hw_orth : ∀ i : Fin n, inner ℝ (v i) w = 0 := by
    intro i
    by_contra hne
    have hpos : 0 < |inner ℝ (v i) w| := abs_pos.2 hne
    obtain ⟨k, _, hk⟩ := hw_cluster 1 (fun _ => v i) |inner ℝ (v i) w| hpos 0
    have h1 := hk ⟨0, Nat.zero_lt_one⟩
    rw [inner_sub_right, (hu_mem k).2 i, zero_sub, abs_neg] at h1
    exact lt_irrefl _ h1
  have hTw_eq : ‖T hW w‖ = M := by
    have hle : ‖T hW w‖ ≤ M := le_csSup hvals_bdd ⟨w, ⟨hw_norm_le, hw_orth⟩, rfl⟩
    refine le_antisymm hle ?_
    by_contra hlt
    push_neg at hlt
    let ε : ℝ := M - ‖T hW w‖
    have hε : 0 < ε := sub_pos.2 hlt
    have htend : Tendsto (fun m : ℕ => 2 * Real.sqrt W * Real.exp W * (W ^ m / (m.factorial : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_pow_div_factorial_zero W).const_mul (2 * Real.sqrt W * Real.exp W)
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.1 htend (ε / 8) (by positivity)
    have hm_bound : 2 * Real.sqrt W * Real.exp W * W ^ m / (m.factorial : ℝ) ≤ ε / 8 := by
      have h1 := hm m le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      linarith [show 2 * Real.sqrt W * Real.exp W * (W ^ m / (m.factorial : ℝ)) =
        2 * Real.sqrt W * Real.exp W * W ^ m / (m.factorial : ℝ) by ring]
    let Csum : ℝ := ∑ j ∈ Finset.range m, (1 / (j.factorial : ℝ)) * ‖psi j‖
    have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg (fun j _ => by positivity)
    let δ : ℝ := ε / (4 * (Csum + 1))
    have hδ : 0 < δ := div_pos hε (by linarith)
    obtain ⟨K0, hK0⟩ := exists_nat_gt (4 / ε)
    obtain ⟨k, hk_ge, hk_U⟩ := hw_cluster m (fun j : Fin m => phi W j.1) δ hδ K0
    have h1_lt : 1 / ((k : ℝ) + 1) < ε / 4 := by
      have hK0' : 4 / ε < (k : ℝ) + 1 := by
        have hk' : (K0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk_ge
        linarith
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hK0'
      linarith
    have htrunc_lt : ‖T_trunc W m (u k - w)‖ < ε / 4 := by
      rw [T_trunc_apply]
      calc ‖∑ j ∈ Finset.range m,
            (((-1 : ℝ) ^ j / (j.factorial : ℝ)) * inner ℝ (phi W j) (u k - w)) • psi j‖
          ≤ ∑ j ∈ Finset.range m,
            ‖(((-1 : ℝ) ^ j / (j.factorial : ℝ)) * inner ℝ (phi W j) (u k - w)) • psi j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range m, ((1 / (j.factorial : ℝ)) * ‖psi j‖) * δ := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
              one_pow, Nat.abs_cast]
            have hmemj : |inner ℝ (phi W j) (u k - w)| < δ :=
              hk_U ⟨j, Finset.mem_range.1 hj⟩
            have h1 : (1 / (j.factorial : ℝ)) * |inner ℝ (phi W j) (u k - w)| * ‖psi j‖ ≤
                (1 / (j.factorial : ℝ)) * δ * ‖psi j‖ := by
              gcongr
            linarith [show (1 / (j.factorial : ℝ)) * δ * ‖psi j‖ =
              (1 / (j.factorial : ℝ)) * ‖psi j‖ * δ by ring]
        _ = Csum * δ := by rw [← Finset.sum_mul]
        _ < ε / 4 := by
            dsimp only [δ]
            rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
            nlinarith
    have hnorm_diff : ‖u k - w‖ ≤ 2 := by
      calc ‖u k - w‖ ≤ ‖u k‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (hu_mem k).1 hw_norm_le
        _ = 2 := by norm_num
    have hrem : ‖T hW (u k - w) - T_trunc W m (u k - w)‖ ≤ ε / 4 := by
      calc ‖T hW (u k - w) - T_trunc W m (u k - w)‖
          ≤ (2 * Real.sqrt W * Real.exp W * W ^ m / (m.factorial : ℝ)) * ‖u k - w‖ :=
            norm_T_sub_T_trunc_le hW m (u k - w)
        _ ≤ (ε / 8) * 2 := mul_le_mul hm_bound hnorm_diff (norm_nonneg _) (by positivity)
        _ = ε / 4 := by ring
    have hTdiff : ‖T hW (u k) - T hW w‖ < ε / 2 := by
      have hrew : T hW (u k) - T hW w =
          (T hW (u k - w) - T_trunc W m (u k - w)) + T_trunc W m (u k - w) := by
        rw [map_sub]; abel
      rw [hrew]
      calc ‖(T hW (u k - w) - T_trunc W m (u k - w)) + T_trunc W m (u k - w)‖
          ≤ ‖T hW (u k - w) - T_trunc W m (u k - w)‖ + ‖T_trunc W m (u k - w)‖ := norm_add_le _ _
        _ < ε / 4 + ε / 4 := add_lt_add_of_le_of_lt hrem htrunc_lt
        _ = ε / 2 := by ring
    have hUk := hu_gt k
    have htri : ‖T hW (u k)‖ - ‖T hW w‖ ≤ ‖T hW (u k) - T hW w‖ := norm_sub_norm_le _ _
    linarith
  -- Deduce ‖w‖ = 1
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hTw_eq
    linarith
  have hw_norm : ‖w‖ = 1 := by
    refine le_antisymm hw_norm_le ?_
    by_contra hlt
    push_neg at hlt
    let w1 : L2Icc (-W) W := ‖w‖⁻¹ • w
    have hw1_mem : w1 ∈ S := by
      refine ⟨?_, fun i => by rw [inner_smul_right, hw_orth i, mul_zero]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hw_ne)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw_ne)]
    have hTw1_le : ‖T hW w1‖ ≤ M := le_csSup hvals_bdd ⟨w1, hw1_mem, rfl⟩
    have hTw1_eq : ‖T hW w1‖ = ‖w‖⁻¹ * M := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hw_ne)), hTw_eq]
    have hgt : M < ‖w‖⁻¹ * M := by
      have h1 : 1 < ‖w‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.2 hw_ne)).2 hlt
      nlinarith
    linarith
  refine ⟨w, hw_norm, hw_orth, by rw [hTw_eq]; positivity, ?_⟩
  intro u hu_orth
  by_cases hu0 : u = 0
  · simp [hu0]
  · let u1 : L2Icc (-W) W := ‖u‖⁻¹ • u
    have hu1_mem : u1 ∈ S := by
      refine ⟨?_, fun i => by rw [inner_smul_right, hu_orth i, mul_zero]⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hu0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]
    have hTu1 : ‖T hW u1‖ ≤ M := le_csSup hvals_bdd ⟨u1, hu1_mem, rfl⟩
    have hTu : ‖T hW u‖ ≤ M * ‖u‖ := by
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hu0))] at hTu1
      have hpos : 0 < ‖u‖ := norm_pos_iff.2 hu0
      have := mul_le_mul_of_nonneg_right hTu1 hpos.le
      rw [mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul] at this
      exact this
    rw [hTw_eq]
    have hnn : 0 ≤ ‖T hW u‖ := norm_nonneg _
    have hnn2 : 0 ≤ M * ‖u‖ := by positivity
    nlinarith [show (M * ‖u‖) ^ 2 = M ^ 2 * ‖u‖ ^ 2 by ring]

def A {W : ℝ} (hW : 0 < W) : L2Icc (-W) W →L[ℝ] L2Icc (-W) W :=
  (Tadj hW).comp (T hW)

lemma inner_A_eq {W : ℝ} (hW : 0 < W) (x y : L2Icc (-W) W) :
    inner ℝ (A hW x) y = inner ℝ (T hW x) (T hW y) := by
  rw [A, ContinuousLinearMap.comp_apply, real_inner_comm, ← inner_T_eq_inner_Tadj, real_inner_comm]

lemma inner_A_self {W : ℝ} (hW : 0 < W) (x : L2Icc (-W) W) :
    inner ℝ (A hW x) x = ‖T hW x‖ ^ 2 := by
  rw [inner_A_eq, real_inner_self_eq_norm_sq]

lemma inner_A_symm {W : ℝ} (hW : 0 < W) (x y : L2Icc (-W) W) :
    inner ℝ (A hW x) y = inner ℝ x (A hW y) := by
  calc inner ℝ (A hW x) y = inner ℝ (T hW x) (T hW y) := inner_A_eq hW x y
    _ = inner ℝ (T hW y) (T hW x) := real_inner_comm _ _
    _ = inner ℝ (A hW y) x := (inner_A_eq hW y x).symm
    _ = inner ℝ x (A hW y) := real_inner_comm _ _

lemma quadratic_nonpos_imp_linear_zero {b c : ℝ} (h : ∀ t : ℝ, 2 * b * t + c * t ^ 2 ≤ 0) :
    b = 0 := by
  by_contra hb
  let t : ℝ := b / (|c| + 1)
  have ht := h t
  have hden : 0 < |c| + 1 := by positivity
  have h1 : 2 * b * t + c * t ^ 2 = b ^ 2 * (2 * (|c| + 1) + c) / (|c| + 1) ^ 2 := by
    dsimp only [t]; field_simp
  rw [h1] at ht
  have hnum : 0 < b ^ 2 * (2 * (|c| + 1) + c) := by
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hc : 0 < 2 * (|c| + 1) + c := by linarith [neg_abs_le c]
    exact mul_pos hb2 hc
  have hpos : 0 < b ^ 2 * (2 * (|c| + 1) + c) / (|c| + 1) ^ 2 := div_pos hnum (sq_pos_of_pos hden)
  linarith

lemma euler_lagrange_eigenvector {W : ℝ} (hW : 0 < W) {n : ℕ}
    {v : Fin n → L2Icc (-W) W} {lam : Fin n → ℝ}
    (hv_orth : ∀ i j : Fin n, inner ℝ (v i) (v j) = if i = j then 1 else 0)
    (hv_eig : ∀ i : Fin n, A hW (v i) = lam i • v i)
    {w : L2Icc (-W) W} (hw_norm : ‖w‖ = 1)
    (hw_orth : ∀ i : Fin n, inner ℝ (v i) w = 0)
    (hw_max : ∀ u : L2Icc (-W) W, (∀ i : Fin n, inner ℝ (v i) u = 0) →
      ‖T hW u‖ ^ 2 ≤ ‖T hW w‖ ^ 2 * ‖u‖ ^ 2) :
    A hW w = ‖T hW w‖ ^ 2 • w := by
  let μ : ℝ := ‖T hW w‖ ^ 2
  have hAw_orth_sub : ∀ h : L2Icc (-W) W,
      (∀ i : Fin n, inner ℝ (v i) h = 0) → inner ℝ w h = 0 → inner ℝ (A hW w) h = 0 := by
    intro h hh_orth hwh
    refine quadratic_nonpos_imp_linear_zero (c := ‖T hW h‖ ^ 2 - μ * ‖h‖ ^ 2) (fun t => ?_)
    have hu_orth : ∀ i : Fin n, inner ℝ (v i) (w + t • h) = 0 := by
      intro i; rw [inner_add_right, inner_smul_right, hw_orth i, hh_orth i, mul_zero, add_zero]
    have hmax := hw_max (w + t • h) hu_orth
    have hlhs : ‖T hW (w + t • h)‖ ^ 2 = μ + 2 * inner ℝ (A hW w) h * t + ‖T hW h‖ ^ 2 * t ^ 2 := by
      rw [← inner_A_self, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [inner_A_self, inner_A_self, inner_A_symm hW h w, real_inner_comm h (A hW w)]
      dsimp only [μ]; ring
    have hrhs : ‖w + t • h‖ ^ 2 = 1 + ‖h‖ ^ 2 * t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hw_norm, real_inner_comm w h, hwh]
      ring
    rw [hlhs, hrhs] at hmax
    dsimp only [μ] at hmax ⊢
    linarith
  -- Show inner (A w - μ • w) x = 0 for all x
  have hall : ∀ x : L2Icc (-W) W, inner ℝ (A hW w - μ • w) x = 0 := by
    intro x
    let h : L2Icc (-W) W := x - inner ℝ w x • w - ∑ i : Fin n, inner ℝ (v i) x • v i
    have hh_orth : ∀ i : Fin n, inner ℝ (v i) h = 0 := by
      intro i
      dsimp only [h]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, hw_orth i, mul_zero, sub_zero,
        inner_sum]
      have hsum : ∑ j : Fin n, inner ℝ (v i) (inner ℝ (v j) x • v j) = inner ℝ (v i) x := by
        rw [Finset.sum_eq_single i]
        · rw [inner_smul_right, hv_orth i i, if_pos rfl, mul_one]
        · intro j _ hji
          rw [inner_smul_right, hv_orth i j, if_neg hji.symm, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hsum, sub_self]
    have hwh : inner ℝ w h = 0 := by
      dsimp only [h]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hw_norm,
        one_pow, mul_one, sub_self, zero_sub, inner_sum]
      have hsum : ∑ j : Fin n, inner ℝ w (inner ℝ (v j) x • v j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [inner_smul_right, real_inner_comm (v j) w, hw_orth j, mul_zero]
      rw [hsum, neg_zero]
    have hx_eq : x = h + inner ℝ w x • w + ∑ i : Fin n, inner ℝ (v i) x • v i := by
      dsimp only [h]; abel
    rw [hx_eq, inner_add_right, inner_add_right, inner_smul_right, inner_sum]
    have h1 : inner ℝ (A hW w - μ • w) h = 0 := by
      rw [inner_sub_left, inner_smul_left, conj_trivial, hAw_orth_sub h hh_orth hwh, hwh,
        mul_zero, sub_zero]
    have h2 : inner ℝ (A hW w - μ • w) w = 0 := by
      rw [inner_sub_left, inner_smul_left, conj_trivial, inner_A_self, real_inner_self_eq_norm_sq,
        hw_norm, one_pow, mul_one, sub_self]
    have h3 : ∑ i : Fin n, inner ℝ (A hW w - μ • w) (inner ℝ (v i) x • v i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_smul_right, inner_sub_left, inner_smul_left, conj_trivial,
        inner_A_symm, hv_eig i, inner_smul_right, real_inner_comm (v i) w, hw_orth i,
        mul_zero, mul_zero, sub_zero, mul_zero]
    rw [h1, h2, h3, mul_zero, add_zero, add_zero]
  have h0 := hall (A hW w - μ • w)
  rw [real_inner_self_eq_norm_sq] at h0
  have hnorm0 : ‖A hW w - μ • w‖ = 0 := by nlinarith [norm_nonneg (A hW w - μ • w)]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

structure SpectralPrefix {W : ℝ} (hW : 0 < W) (n : ℕ) where
  v : Fin n → L2Icc (-W) W
  lam : Fin n → ℝ
  orth : ∀ i j : Fin n, inner ℝ (v i) (v j) = if i = j then 1 else 0
  pos : ∀ i : Fin n, 0 < lam i
  eig : ∀ i : Fin n, A hW (v i) = lam i • v i
  max : ∀ (i : Fin n) (u : L2Icc (-W) W),
    (∀ j : Fin n, j.1 < i.1 → inner ℝ (v j) u = 0) →
    ‖T hW u‖ ^ 2 ≤ lam i * ‖u‖ ^ 2

def SpectralPrefix.empty {W : ℝ} (hW : 0 < W) : SpectralPrefix hW 0 where
  v := Fin.elim0
  lam := Fin.elim0
  orth := fun i => Fin.elim0 i
  pos := fun i => Fin.elim0 i
  eig := fun i => Fin.elim0 i
  max := fun i => Fin.elim0 i

def SpectralPrefix.extend {W : ℝ} (hW : 0 < W) {n : ℕ} (P : SpectralPrefix hW n) :
    SpectralPrefix hW (n + 1) := by
  let ex := exists_rayleigh_maximizer hW n P.v
  let w : L2Icc (-W) W := Classical.choose ex
  have hw := Classical.choose_spec ex
  have hw_norm : ‖w‖ = 1 := hw.1
  have hw_orth : ∀ i : Fin n, inner ℝ (P.v i) w = 0 := hw.2.1
  have hw_pos : 0 < ‖T hW w‖ ^ 2 := hw.2.2.1
  have hw_max : ∀ u : L2Icc (-W) W, (∀ i : Fin n, inner ℝ (P.v i) u = 0) →
      ‖T hW u‖ ^ 2 ≤ ‖T hW w‖ ^ 2 * ‖u‖ ^ 2 := hw.2.2.2
  have hw_eig : A hW w = ‖T hW w‖ ^ 2 • w :=
    euler_lagrange_eigenvector hW P.orth P.eig hw_norm hw_orth hw_max
  exact
    { v := Fin.snoc P.v w
      lam := Fin.snoc P.lam (‖T hW w‖ ^ 2)
      orth := fun i j => by
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [Fin.snoc_last, real_inner_self_eq_norm_sq, hw_norm]
          · simp [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm, hw_orth j',
              (Fin.castSucc_lt_last j').ne']
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · simp [Fin.snoc_last, Fin.snoc_castSucc, hw_orth i', (Fin.castSucc_lt_last i').ne]
          · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
            exact P.orth i' j'
      pos := fun i => by
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa [Fin.snoc_last] using hw_pos
        · simpa [Fin.snoc_castSucc] using P.pos i'
      eig := fun i => by
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa [Fin.snoc_last] using hw_eig
        · simpa [Fin.snoc_castSucc] using P.eig i'
      max := fun i =>
        Fin.lastCases
          (fun u hu => by
            simp only [Fin.snoc_last]
            exact hw_max u (fun j => by
              have hj := hu j.castSucc (Fin.castSucc_lt_last j)
              simpa [Fin.snoc_castSucc] using hj))
          (fun i' u hu => by
            simp only [Fin.snoc_castSucc]
            exact P.max i' u (fun j hj => by
              have hj' := hu j.castSucc hj
              simpa [Fin.snoc_castSucc] using hj'))
          i }

def spectralTower {W : ℝ} (hW : 0 < W) : ∀ n : ℕ, SpectralPrefix hW n
  | 0 => SpectralPrefix.empty hW
  | n + 1 => (spectralTower hW n).extend hW

lemma spectralTower_v_compat {W : ℝ} (hW : 0 < W) {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (spectralTower hW n).v ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (spectralTower hW m).v i := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    change (Fin.snoc (spectralTower hW k).v _ : Fin (k + 1) → L2Icc (-W) W)
      (Fin.castSucc ⟨i.1, lt_of_lt_of_le i.2 hmk⟩) = _
    rw [Fin.snoc_castSucc]
    exact ih

lemma spectralTower_lam_compat {W : ℝ} (hW : 0 < W) {m n : ℕ} (hmn : m ≤ n) (i : Fin m) :
    (spectralTower hW n).lam ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (spectralTower hW m).lam i := by
  induction hmn with
  | refl => rfl
  | @step k hmk ih =>
    change (Fin.snoc (spectralTower hW k).lam _ : Fin (k + 1) → ℝ)
      (Fin.castSucc ⟨i.1, lt_of_lt_of_le i.2 hmk⟩) = _
    rw [Fin.snoc_castSucc]
    exact ih

def vSeq {W : ℝ} (hW : 0 < W) (n : ℕ) : L2Icc (-W) W :=
  (spectralTower hW (n + 1)).v ⟨n, Nat.lt_succ_self n⟩

def lamSeq {W : ℝ} (hW : 0 < W) (n : ℕ) : ℝ :=
  (spectralTower hW (n + 1)).lam ⟨n, Nat.lt_succ_self n⟩

def sigmaSeq {W : ℝ} (hW : 0 < W) (n : ℕ) : ℝ :=
  Real.sqrt (lamSeq hW n)

lemma vSeq_eq_tower {W : ℝ} (hW : 0 < W) {n m : ℕ} (h : n < m) :
    (spectralTower hW m).v ⟨n, h⟩ = vSeq hW n :=
  spectralTower_v_compat hW (Nat.succ_le_of_lt h) ⟨n, Nat.lt_succ_self n⟩

lemma lamSeq_eq_tower {W : ℝ} (hW : 0 < W) {n m : ℕ} (h : n < m) :
    (spectralTower hW m).lam ⟨n, h⟩ = lamSeq hW n :=
  spectralTower_lam_compat hW (Nat.succ_le_of_lt h) ⟨n, Nat.lt_succ_self n⟩

lemma vSeq_orth {W : ℝ} (hW : 0 < W) (i j : ℕ) :
    inner ℝ (vSeq hW i) (vSeq hW j) = if i = j then 1 else 0 := by
  let m : ℕ := max i j + 1
  have hi : i < m := Nat.lt_succ_of_le (le_max_left i j)
  have hj : j < m := Nat.lt_succ_of_le (le_max_right i j)
  rw [← vSeq_eq_tower hW hi, ← vSeq_eq_tower hW hj, (spectralTower hW m).orth]
  simp [Fin.ext_iff]

lemma lamSeq_pos {W : ℝ} (hW : 0 < W) (n : ℕ) : 0 < lamSeq hW n :=
  (spectralTower hW (n + 1)).pos ⟨n, Nat.lt_succ_self n⟩

lemma sigmaSeq_pos {W : ℝ} (hW : 0 < W) (n : ℕ) : 0 < sigmaSeq hW n :=
  Real.sqrt_pos.2 (lamSeq_pos hW n)

lemma sigmaSeq_sq {W : ℝ} (hW : 0 < W) (n : ℕ) : (sigmaSeq hW n) ^ 2 = lamSeq hW n :=
  Real.sq_sqrt (lamSeq_pos hW n).le

lemma vSeq_eig {W : ℝ} (hW : 0 < W) (n : ℕ) :
    A hW (vSeq hW n) = lamSeq hW n • vSeq hW n :=
  (spectralTower hW (n + 1)).eig ⟨n, Nat.lt_succ_self n⟩

lemma vSeq_max {W : ℝ} (hW : 0 < W) (n : ℕ) (u : L2Icc (-W) W)
    (hu : ∀ j < n, inner ℝ (vSeq hW j) u = 0) :
    ‖T hW u‖ ^ 2 ≤ lamSeq hW n * ‖u‖ ^ 2 := by
  have h := (spectralTower hW (n + 1)).max ⟨n, Nat.lt_succ_self n⟩ u (fun j hj => by
    rw [vSeq_eq_tower hW j.2]
    exact hu j.1 hj)
  exact h

lemma lamSeq_antitone {W : ℝ} (hW : 0 < W) : Antitone (lamSeq hW) := by
  intro i j hij
  have horth : ∀ k < i, inner ℝ (vSeq hW k) (vSeq hW j) = 0 := by
    intro k hk
    rw [vSeq_orth, if_neg (by omega)]
  have hmax := vSeq_max hW i (vSeq hW j) horth
  have hnorm : ‖vSeq hW j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, vSeq_orth, if_pos rfl]
  have hTnorm : ‖T hW (vSeq hW j)‖ ^ 2 = lamSeq hW j := by
    rw [← inner_A_self, vSeq_eig, inner_smul_left, conj_trivial, vSeq_orth, if_pos rfl, mul_one]
  rw [hTnorm, hnorm, mul_one] at hmax
  exact hmax

lemma sigmaSeq_antitone {W : ℝ} (hW : 0 < W) : Antitone (sigmaSeq hW) :=
  fun _ _ hij => Real.sqrt_le_sqrt (lamSeq_antitone hW hij)

/-! ### Section 5: Courant-Fischer factorial bound, completeness, continuous representatives -/

lemma sigmaSeq_le_factorial {W : ℝ} (hW : 0 < W) (n : ℕ) :
    sigmaSeq hW n ≤ 2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ) := by
  let S : (Fin (n + 1) → ℝ) →ₗ[ℝ] L2Icc (-W) W :=
    { toFun := fun c => ∑ j : Fin (n + 1), c j • vSeq hW j.1
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [Finset.smul_sum, mul_smul] }
  let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun c k => inner ℝ (phi W k.1) (S c)
      map_add' := fun c₁ c₂ => by ext k; simp [inner_add_right]
      map_smul' := fun r c => by ext k; simp [inner_smul_right] }
  obtain ⟨c, hc_ne, hLc⟩ := exists_ne_zero_ker_fin L
  let w : L2Icc (-W) W := S c
  have hw_norm_sq : ‖w‖ ^ 2 = ∑ j : Fin (n + 1), (c j) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [w, S]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, conj_trivial]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [vSeq_orth, if_pos rfl]; ring
    · intro k _ hkj
      have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h).symm
      rw [vSeq_orth, if_neg hne.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by norm_num)] at hw_norm_sq
    have hsum0 : ∑ j : Fin (n + 1), (c j) ^ 2 = 0 := hw_norm_sq.symm
    apply hc_ne
    ext j
    have hj0 : (c j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (c k))).1 hsum0 j (Finset.mem_univ j)
    exact sq_eq_zero_iff.1 hj0
  have hTw_ge : lamSeq hW n * ‖w‖ ^ 2 ≤ ‖T hW w‖ ^ 2 := by
    rw [← inner_A_self, hw_norm_sq]
    dsimp only [w, S]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, conj_trivial]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [vSeq_eig, inner_smul_left, conj_trivial, vSeq_orth, if_pos rfl, mul_one]
      have hle : lamSeq hW n ≤ lamSeq hW j.1 := lamSeq_antitone hW (Nat.le_of_lt_succ j.2)
      nlinarith [sq_nonneg (c j)]
    · intro k _ hkj
      have hne : j.1 ≠ k.1 := fun h => hkj (Fin.ext h).symm
      rw [vSeq_eig, inner_smul_left, conj_trivial, vSeq_orth, if_neg hne.symm, mul_zero, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hT_trunc_zero : T_trunc W n w = 0 := by
    rw [T_trunc_apply]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' := congr_fun hLc ⟨k, Finset.mem_range.1 hk⟩
    change inner ℝ (phi W k) w = 0 at hk'
    rw [hk', mul_zero, zero_smul]
  have hTw_le : ‖T hW w‖ ≤ (2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ)) * ‖w‖ := by
    have h1 := norm_T_sub_T_trunc_le hW n w
    rwa [hT_trunc_zero, sub_zero] at h1
  have hsigma_le : sigmaSeq hW n * ‖w‖ ≤ ‖T hW w‖ := by
    have hsq : (sigmaSeq hW n * ‖w‖) ^ 2 ≤ ‖T hW w‖ ^ 2 := by
      rw [mul_pow, sigmaSeq_sq]; exact hTw_ge
    have hnn1 : 0 ≤ sigmaSeq hW n * ‖w‖ := mul_nonneg (sigmaSeq_pos hW n).le (norm_nonneg w)
    have hnn2 : 0 ≤ ‖T hW w‖ := norm_nonneg _
    nlinarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
  have hmul : sigmaSeq hW n * ‖w‖ ≤
      (2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ)) * ‖w‖ :=
    hsigma_le.trans hTw_le
  exact le_of_mul_le_mul_right hmul hw_pos

lemma vSeq_complete {W : ℝ} (hW : 0 < W) (u : L2Icc (-W) W)
    (hu : ∀ n : ℕ, inner ℝ (vSeq hW n) u = 0) : u = 0 := by
  have hle : ∀ n : ℕ, ‖T hW u‖ ≤
      (2 * Real.sqrt W * Real.exp W * (W ^ n / (n.factorial : ℝ))) * ‖u‖ := by
    intro n
    have hmax := vSeq_max hW n u (fun j _ => hu j)
    have hsig := sigmaSeq_le_factorial hW n
    have h1 : ‖T hW u‖ ^ 2 ≤ (sigmaSeq hW n * ‖u‖) ^ 2 := by
      rw [mul_pow, sigmaSeq_sq]; exact hmax
    have h2 : ‖T hW u‖ ≤ sigmaSeq hW n * ‖u‖ := by
      have hnn : 0 ≤ sigmaSeq hW n * ‖u‖ := mul_nonneg (sigmaSeq_pos hW n).le (norm_nonneg u)
      nlinarith [norm_nonneg (T hW u)]
    calc ‖T hW u‖ ≤ sigmaSeq hW n * ‖u‖ := h2
      _ ≤ (2 * Real.sqrt W * Real.exp W * W ^ n / (n.factorial : ℝ)) * ‖u‖ :=
          mul_le_mul_of_nonneg_right hsig (norm_nonneg u)
      _ = (2 * Real.sqrt W * Real.exp W * (W ^ n / (n.factorial : ℝ))) * ‖u‖ := by ring
  have htend : Tendsto
      (fun n : ℕ => (2 * Real.sqrt W * Real.exp W * (W ^ n / (n.factorial : ℝ))) * ‖u‖)
      atTop (nhds 0) := by
    simpa using ((tendsto_pow_div_factorial_zero W).const_mul (2 * Real.sqrt W * Real.exp W)).mul_const ‖u‖
  have hnorm0 : ‖T hW u‖ ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hTu0 : T hW u = 0 := norm_eq_zero.1 (le_antisymm hnorm0 (norm_nonneg _))
  exact T_injective hW (by rw [hTu0, map_zero])

def uSeq {W : ℝ} (hW : 0 < W) (n : ℕ) : L2Icc (-1) 1 :=
  (sigmaSeq hW n)⁻¹ • T hW (vSeq hW n)

lemma uSeq_orth {W : ℝ} (hW : 0 < W) (i j : ℕ) :
    inner ℝ (uSeq hW i) (uSeq hW j) = if i = j then 1 else 0 := by
  unfold uSeq
  rw [inner_smul_left, inner_smul_right, conj_trivial, ← inner_A_eq, vSeq_eig,
    inner_smul_left, conj_trivial, vSeq_orth]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, mul_one, ← sigmaSeq_sq]
    have hpos : sigmaSeq hW i ≠ 0 := (sigmaSeq_pos hW i).ne'
    field_simp
  · simp [hij]

lemma Tadj_uSeq {W : ℝ} (hW : 0 < W) (n : ℕ) :
    Tadj hW (uSeq hW n) = sigmaSeq hW n • vSeq hW n := by
  unfold uSeq
  rw [map_smul]
  change (sigmaSeq hW n)⁻¹ • A hW (vSeq hW n) = _
  rw [vSeq_eig, smul_smul, ← sigmaSeq_sq]
  have hpos : sigmaSeq hW n ≠ 0 := (sigmaSeq_pos hW n).ne'
  congr 1
  field_simp

lemma uSeq_complete {W : ℝ} (hW : 0 < W) (f : L2Icc (-1) 1)
    (hf : ∀ n : ℕ, inner ℝ (uSeq hW n) f = 0) : f = 0 := by
  have horth : ∀ n : ℕ, inner ℝ (vSeq hW n) (Tadj hW f) = 0 := by
    intro n
    have h0 := hf n
    unfold uSeq at h0
    rw [inner_smul_left, conj_trivial, inner_T_eq_inner_Tadj] at h0
    exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (sigmaSeq_pos hW n).ne')
  have hTf0 : Tadj hW f = 0 := vSeq_complete hW (Tadj hW f) horth
  exact Tadj_injective hW (by rw [hTf0, map_zero])

/-! ### Continuous pointwise representatives -/

def uRep {W : ℝ} (hW : 0 < W) (n : ℕ) (x : ℝ) : ℝ :=
  (sigmaSeq hW n)⁻¹ * T_fun W (vSeq hW n) x

def vRep {W : ℝ} (hW : 0 < W) (n : ℕ) (y : ℝ) : ℝ :=
  (sigmaSeq hW n)⁻¹ * Tadj_fun (uSeq hW n) y

lemma uRep_ae_eq {W : ℝ} (hW : 0 < W) (n : ℕ) :
    uRep hW n =ᵐ[μIcc (-1) 1] ((uSeq hW n : L2Icc (-1) 1) : ℝ → ℝ) := by
  filter_upwards [Lp.coeFn_smul (sigmaSeq hW n)⁻¹ (T hW (vSeq hW n)),
    T_coeFn_ae hW (vSeq hW n)] with x hx1 hx2
  unfold uRep uSeq
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]

lemma vRep_ae_eq {W : ℝ} (hW : 0 < W) (n : ℕ) :
    vRep hW n =ᵐ[μIcc (-W) W] ((vSeq hW n : L2Icc (-W) W) : ℝ → ℝ) := by
  have hv_eq : vSeq hW n = (sigmaSeq hW n)⁻¹ • Tadj hW (uSeq hW n) := by
    rw [Tadj_uSeq, smul_smul, inv_mul_cancel₀ (sigmaSeq_pos hW n).ne', one_smul]
  filter_upwards [Lp.coeFn_smul (sigmaSeq hW n)⁻¹ (Tadj hW (uSeq hW n)),
    Tadj_coeFn_ae hW (uSeq hW n)] with y hy1 hy2
  unfold vRep
  rw [hv_eq, hy1, Pi.smul_apply, smul_eq_mul, hy2]

end MO257447

theorem OMA.solution : type_of% @OMA.S_mo_257447.main := by
  intro W hW
  refine ⟨MO257447.uRep hW, MO257447.vRep hW, MO257447.sigmaSeq hW, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- CompleteOrthonormal (-1) 1 uRep
    refine ⟨?_, ?_, ?_⟩
    · intro n
      exact continuousOn_const.mul (MO257447.continuousOn_T_fun hW (MO257447.vSeq hW n))
    · intro i j
      rw [MO257447.intervalIntegral_eq_integral_μIcc (by norm_num : (-1 : ℝ) ≤ 1)]
      have hae : (fun x => MO257447.uRep hW i x * MO257447.uRep hW j x) =ᵐ[MO257447.μIcc (-1) 1]
          fun x => (MO257447.uSeq hW i : ℝ → ℝ) x * (MO257447.uSeq hW j : ℝ → ℝ) x := by
        filter_upwards [MO257447.uRep_ae_eq hW i, MO257447.uRep_ae_eq hW j] with x h1 h2
        rw [h1, h2]
      rw [MeasureTheory.integral_congr_ae hae, ← MO257447.inner_L2Icc_eq_integral, MO257447.uSeq_orth]
    · intro f hf horth
      let fLp : MO257447.L2Icc (-1) 1 := hf.toLp f
      have hf0 : fLp = 0 := by
        refine MO257447.uSeq_complete hW fLp fun i => ?_
        rw [MO257447.inner_L2Icc_eq_integral]
        have hae : (fun x => (MO257447.uSeq hW i : ℝ → ℝ) x * (fLp : ℝ → ℝ) x) =ᵐ[MO257447.μIcc (-1) 1]
            fun x => f x * MO257447.uRep hW i x := by
          filter_upwards [MO257447.uRep_ae_eq hW i, MeasureTheory.MemLp.coeFn_toLp hf] with x h1 h2
          rw [← h1, h2, mul_comm]
        rw [MeasureTheory.integral_congr_ae hae, ← MO257447.intervalIntegral_eq_integral_μIcc (by norm_num)]
        exact horth i
      have h1 : (fLp : ℝ → ℝ) =ᵐ[MO257447.μIcc (-1) 1] f := MeasureTheory.MemLp.coeFn_toLp hf
      have h2 : (fLp : ℝ → ℝ) =ᵐ[MO257447.μIcc (-1) 1] 0 := by
        rw [hf0]; exact MeasureTheory.Lp.coeFn_zero ℝ 2 _
      exact h1.symm.trans h2
  · -- CompleteOrthonormal (-W) W vRep
    refine ⟨?_, ?_, ?_⟩
    · intro n
      exact continuousOn_const.mul (MO257447.continuousOn_Tadj_fun hW (MO257447.uSeq hW n))
    · intro i j
      rw [MO257447.intervalIntegral_eq_integral_μIcc (by linarith : -W ≤ W)]
      have hae : (fun y => MO257447.vRep hW i y * MO257447.vRep hW j y) =ᵐ[MO257447.μIcc (-W) W]
          fun y => (MO257447.vSeq hW i : ℝ → ℝ) y * (MO257447.vSeq hW j : ℝ → ℝ) y := by
        filter_upwards [MO257447.vRep_ae_eq hW i, MO257447.vRep_ae_eq hW j] with y h1 h2
        rw [h1, h2]
      rw [MeasureTheory.integral_congr_ae hae, ← MO257447.inner_L2Icc_eq_integral, MO257447.vSeq_orth]
    · intro f hf horth
      let fLp : MO257447.L2Icc (-W) W := hf.toLp f
      have hf0 : fLp = 0 := by
        refine MO257447.vSeq_complete hW fLp fun i => ?_
        rw [MO257447.inner_L2Icc_eq_integral]
        have hae : (fun y => (MO257447.vSeq hW i : ℝ → ℝ) y * (fLp : ℝ → ℝ) y) =ᵐ[MO257447.μIcc (-W) W]
            fun y => f y * MO257447.vRep hW i y := by
          filter_upwards [MO257447.vRep_ae_eq hW i, MeasureTheory.MemLp.coeFn_toLp hf] with y h1 h2
          rw [← h1, h2, mul_comm]
        rw [MeasureTheory.integral_congr_ae hae, ← MO257447.intervalIntegral_eq_integral_μIcc (by linarith)]
        exact horth i
      have h1 : (fLp : ℝ → ℝ) =ᵐ[MO257447.μIcc (-W) W] f := MeasureTheory.MemLp.coeFn_toLp hf
      have h2 : (fLp : ℝ → ℝ) =ᵐ[MO257447.μIcc (-W) W] 0 := by
        rw [hf0]; exact MeasureTheory.Lp.coeFn_zero ℝ 2 _
      exact h1.symm.trans h2
  · exact MO257447.sigmaSeq_antitone hW
  · intro n
    exact ⟨MO257447.sigmaSeq_pos hW n, MO257447.sigmaSeq_le_factorial hW n⟩
  · -- Integral equation 1: ∫_{-W}^W K(x,y) v_n(y) dy = σ_n * u_n(x)
    intro n x _
    rw [MO257447.intervalIntegral_eq_integral_μIcc (by linarith : -W ≤ W)]
    have hae : (fun y => (Real.exp (-(x * y)) / Real.cosh y) * MO257447.vRep hW n y) =ᵐ[MO257447.μIcc (-W) W]
        fun y => MO257447.K x y * (MO257447.vSeq hW n : ℝ → ℝ) y := by
      filter_upwards [MO257447.vRep_ae_eq hW n] with y hy
      rw [hy]; rfl
    rw [MeasureTheory.integral_congr_ae hae]
    unfold MO257447.uRep MO257447.T_fun
    rw [mul_inv_cancel_left₀ (MO257447.sigmaSeq_pos hW n).ne']
  · -- Integral equation 2: ∫_{-1}^1 K(x,y) u_n(x) dx = σ_n * v_n(y)
    intro n y _
    rw [MO257447.intervalIntegral_eq_integral_μIcc (by norm_num : (-1 : ℝ) ≤ 1)]
    have hae : (fun x => (Real.exp (-(x * y)) / Real.cosh y) * MO257447.uRep hW n x) =ᵐ[MO257447.μIcc (-1) 1]
        fun x => MO257447.K x y * (MO257447.uSeq hW n : ℝ → ℝ) x := by
      filter_upwards [MO257447.uRep_ae_eq hW n] with x hx
      rw [hx]; rfl
    rw [MeasureTheory.integral_congr_ae hae]
    unfold MO257447.vRep MO257447.Tadj_fun
    rw [mul_inv_cancel_left₀ (MO257447.sigmaSeq_pos hW n).ne']

end
