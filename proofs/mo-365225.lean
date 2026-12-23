import OMAStatements.S_mo_365225
import Mathlib

open MeasureTheory Filter Topology

namespace W234

lemma rl (K : Set (ℝ × ℝ)) (hK : IsCompact K) (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) (m : ℝ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ∫ x, Real.cos (2 * Real.pi * (m * n) * x.1) * φ x ∂(volume.restrict K))
      atTop (𝓝 0) := by
  set f : ℝ × ℝ → ℂ := fun v => ((K.indicator φ v : ℝ) : ℂ) with hf
  have hRL := tendsto_integral_exp_smul_cocompact f (volume : Measure (ℝ × ℝ))
  let w : ℕ → StrongDual ℝ (ℝ × ℝ) := fun n => (m * n : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
  have hw : Tendsto w atTop (cocompact _) := by
    apply tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : StrongDual ℝ (ℝ × ℝ))
    simp only [dist_zero_right]
    apply tendsto_atTop_mono (f := fun n : ℕ => m * n)
    · intro n
      have h1 := (w n).le_opNorm ((1 : ℝ), (0 : ℝ))
      have h2 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
      rw [h2, mul_one] at h1
      have h3 : (w n) ((1 : ℝ), (0 : ℝ)) = m * n := by simp [w]
      rw [h3, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      exact h1
    · exact Tendsto.const_mul_atTop hm tendsto_natCast_atTop_atTop
  have h := (Complex.continuous_re.tendsto 0).comp (hRL.comp hw)
  simp only [Complex.zero_re] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply]
  have hint : Integrable f volume := by
    have : Integrable (K.indicator φ) volume := by
      rw [integrable_indicator_iff hK.measurableSet]
      exact φ.continuous.continuousOn.integrableOn_compact hK
    exact this.ofReal
  have hint2 : Integrable (fun v => Real.fourierChar (-(w n) v) • f v) volume :=
    hint.mono (((Real.continuous_fourierChar.comp (w n).continuous.neg).aestronglyMeasurable).smul
      hint.aestronglyMeasurable) (Eventually.of_forall fun v => by simp [Circle.norm_smul])
  refine (integral_re hint2).symm.trans ?_
  rw [← integral_indicator hK.measurableSet]
  congr 1
  funext v
  by_cases hv : v ∈ K
  · rw [Set.indicator_of_mem hv]
    simp only [f, Set.indicator_of_mem hv, Circle.smul_def, Real.fourierChar_apply]
    change (Complex.exp (↑(2 * Real.pi * -(w n) v) * Complex.I) * ((φ v : ℝ) : ℂ)).re = _
    rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    simp [w, Real.cos_neg]
    left; ring_nf
  · simp [f, hv]

noncomputable def K : Set (ℝ × ℝ) := Set.Icc 0 1
noncomputable def B (n : ℕ) : Set (ℝ × ℝ) := Set.Icc 0 ((1 / ((n : ℝ) + 1)), (1 / ((n : ℝ) + 1)))
noncomputable def c (m : ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ := Real.cos (2 * Real.pi * (m * n) * x.1)
noncomputable def g (n : ℕ) (x : ℝ × ℝ) : ℝ := 1 / 2 + c 1 n x / 4
noncomputable def l (n : ℕ) (x : ℝ × ℝ) : ℝ := 2 + c 1 n x
noncomputable def bump (n : ℕ) (x : ℝ × ℝ) : ℝ := ((n : ℝ) + 1) ^ 2 * (B n).indicator 1 x

lemma K_compact : IsCompact K := isCompact_Icc

lemma vol_B (n : ℕ) : volume (B n) = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
  rw [B, Set.Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.volume_Icc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

lemma vol_K : volume K = 1 := by
  rw [K, Set.Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma B_sub (n : ℕ) : B n ⊆ K := by
  intro x hx
  simp only [B, K, Set.mem_Icc] at hx ⊢
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  refine ⟨hx.1, ?_⟩
  exact Prod.mk_le_mk.2 ⟨hx.2.1.trans h1, hx.2.2.trans h1⟩

lemma c_cont (m : ℝ) (n : ℕ) : Continuous (c m n) := by unfold c; fun_prop

lemma c_abs (m : ℝ) (n : ℕ) (x) : |c m n x| ≤ 1 := Real.abs_cos_le_one _

lemma gl_eq (n : ℕ) (x : ℝ × ℝ) : g n x * l n x = 9 / 8 + c 1 n x + c 2 n x / 8 := by
  have : c 2 n x = 2 * c 1 n x ^ 2 - 1 := by
    simp only [c]
    rw [← Real.cos_two_mul]; congr 1; ring
  rw [this]; simp only [g, l]; ring

lemma g_bds (n : ℕ) (x) : 1 / 4 ≤ g n x ∧ g n x ≤ 3 / 4 := by
  have := abs_le.1 (c_abs 1 n x); simp only [g]; constructor <;> linarith

lemma l_bds (n : ℕ) (x) : 1 ≤ l n x ∧ l n x ≤ 3 := by
  have := abs_le.1 (c_abs 1 n x); simp only [l]; constructor <;> linarith

lemma bump_nonneg (n : ℕ) (x) : 0 ≤ bump n x := by
  unfold bump; apply mul_nonneg (by positivity)
  by_cases h : x ∈ B n <;> simp [h]

instance : IsFiniteMeasure (volume.restrict K) :=
  isFiniteMeasure_restrict.2 (by rw [vol_K]; simp)

lemma int_bdd (f : ℝ × ℝ → ℝ) (hf : AEStronglyMeasurable f (volume.restrict K)) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) : Integrable f (volume.restrict K) :=
  Integrable.of_bound hf C (Eventually.of_forall fun x => by simpa using hC x)

lemma int_wd (h : ℝ × ℝ → ℝ) (hm : Measurable h) (h0 : ∀ x, 0 ≤ h x) (φ : ℝ × ℝ → ℝ) :
    ∫ x, φ x ∂((volume.restrict K).withDensity (fun x => ENNReal.ofReal (h x))) =
      ∫ x, h x * φ x ∂(volume.restrict K) := by
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x; rw [ENNReal.toReal_ofReal (h0 x), smul_eq_mul]


lemma B_meas (n : ℕ) : MeasurableSet (B n) := measurableSet_Icc

lemma volB_real (n : ℕ) : volume.real (B n) = 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [measureReal_def, vol_B, ENNReal.toReal_ofReal (by positivity)]

lemma bump_int (n : ℕ) (f : ℝ × ℝ → ℝ) :
    ∫ x, bump n x * f x ∂(volume.restrict K) = ((n : ℝ) + 1) ^ 2 * ∫ x in B n, f x := by
  have : (fun x => bump n x * f x) = fun x => ((n : ℝ) + 1) ^ 2 * (B n).indicator f x := by
    funext x; by_cases h : x ∈ B n <;> simp [bump, h]
  rw [this, integral_const_mul, integral_indicator (B_meas n), Measure.restrict_restrict (B_meas n),
    Set.inter_eq_left.2 (B_sub n)]

lemma bump_tendsto (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Tendsto (fun n => ∫ x, bump n x * φ x ∂(volume.restrict K)) atTop (𝓝 (φ 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hφ⟩ := Metric.continuousAt_iff.1 φ.continuous.continuousAt (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun n hn => ?_⟩
  rw [bump_int]
  have hfin : volume (B n) < ⊤ := by rw [vol_B]; exact ENNReal.ofReal_lt_top
  have hconst : φ 0 = ((n : ℝ) + 1) ^ 2 * ∫ x in B n, φ 0 := by
    rw [setIntegral_const, volB_real, smul_eq_mul]; field_simp
  rw [hconst, dist_eq_norm, ← mul_sub, ← integral_sub, norm_mul]
  · have hb : ‖∫ x in B n, (φ x - φ 0)‖ ≤ ε / 2 * volume.real (B n) := by
      apply norm_setIntegral_le_of_norm_le_const hfin
      intro x hx
      have hx' : dist x 0 < δ := by
        simp only [B, Set.mem_Icc] at hx
        rw [Prod.dist_eq]
        simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity); exact_mod_cast Nat.add_le_add_right hn 1
        have a1 := hx.1; have a2 := hx.2
        rw [Prod.le_def] at a1 a2
        simp only [Prod.fst_zero, Prod.snd_zero] at a1 a2
        rw [abs_of_nonneg a1.1, abs_of_nonneg a1.2]
        exact max_lt (by linarith [a2.1]) (by linarith [a2.2])
      exact (hφ hx').le
    rw [volB_real] at hb
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    calc ((n : ℝ) + 1) ^ 2 * ‖∫ x in B n, (φ x - φ 0)‖ ≤ ((n : ℝ) + 1) ^ 2 * (ε / 2 * (1 / ((n : ℝ) + 1) ^ 2)) :=
          mul_le_mul_of_nonneg_left hb hpos.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  · exact φ.continuous.continuousOn.integrableOn_compact (isCompact_Icc)
  · exact integrableOn_const hfin.ne


noncomputable def ξ (n : ℕ) (x : ℝ × ℝ) : ENNReal := ENNReal.ofReal (g n x * l n x)
noncomputable def lam (n : ℕ) (x : ℝ × ℝ) : ENNReal := ENNReal.ofReal (l n x + bump n x)

lemma bump_meas (n : ℕ) : Measurable (bump n) := by
  unfold bump; exact measurable_const.mul (measurable_const.indicator (B_meas n))

lemma g_cont (n : ℕ) : Continuous (g n) := by unfold g; have := c_cont 1 n; fun_prop
lemma l_cont (n : ℕ) : Continuous (l n) := by unfold l; have := c_cont 1 n; fun_prop

lemma ic (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) (m : ℝ) (n : ℕ) :
    Integrable (fun x => c m n x * φ x) (volume.restrict K) :=
  int_bdd _ ((c_cont m n).mul φ.continuous).aestronglyMeasurable ‖φ‖ fun x => by
    rw [abs_mul]
    calc |c m n x| * |φ x| ≤ 1 * ‖φ‖ :=
          mul_le_mul (c_abs m n x) (by simpa using φ.norm_coe_le_norm x) (abs_nonneg _) zero_le_one
      _ = ‖φ‖ := one_mul _

lemma rlK (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) (m : ℝ) (hm : 0 < m) :
    Tendsto (fun n : ℕ => ∫ x, c m n x * φ x ∂(volume.restrict K)) atTop (𝓝 0) :=
  rl K K_compact φ m hm

lemma iφ (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) : Integrable φ (volume.restrict K) :=
  φ.integrable _

lemma W1 (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Tendsto (fun n => ∫ x, φ x ∂((volume.restrict K).withDensity (ξ n))) atTop
      (𝓝 (∫ x, φ x ∂((9 / 8 : ENNReal) • volume.restrict K))) := by
  have e : ∀ n, ∫ x, φ x ∂((volume.restrict K).withDensity (ξ n)) =
      9 / 8 * ∫ x, φ x ∂(volume.restrict K) + ∫ x, c 1 n x * φ x ∂(volume.restrict K)
        + 1 / 8 * ∫ x, c 2 n x * φ x ∂(volume.restrict K) := by
    intro n
    unfold ξ
    rw [int_wd (fun x => g n x * l n x) (((g_cont n).mul (l_cont n)).measurable)
      (fun x => mul_nonneg (by linarith [(g_bds n x).1]) (by linarith [(l_bds n x).1]))]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add, ← integral_add]
    · congr 1; funext x; rw [gl_eq]; ring
    · exact (iφ φ).const_mul _ |>.add (ic φ 1 n)
    · exact (ic φ 2 n).const_mul _
    · exact (iφ φ).const_mul _
    · exact ic φ 1 n
  simp_rw [e]
  rw [integral_smul_measure]
  have h := ((tendsto_const_nhds (x := 9 / 8 * ∫ x, φ x ∂(volume.restrict K))).add (rlK φ 1 one_pos)).add
    ((rlK φ 2 two_pos).const_mul (1 / 8))
  convert h using 2
  simp only [smul_eq_mul, add_zero, mul_zero]
  congr 1
  rw [ENNReal.toReal_div]; norm_num

lemma W2 (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Tendsto (fun n => ∫ x, φ x ∂((volume.restrict K).withDensity (lam n))) atTop
      (𝓝 (∫ x, φ x ∂((2 : ENNReal) • volume.restrict K + Measure.dirac 0))) := by
  have e : ∀ n, ∫ x, φ x ∂((volume.restrict K).withDensity (lam n)) =
      2 * ∫ x, φ x ∂(volume.restrict K) + ∫ x, c 1 n x * φ x ∂(volume.restrict K)
        + ∫ x, bump n x * φ x ∂(volume.restrict K) := by
    intro n
    unfold lam
    rw [int_wd (fun x => l n x + bump n x) ((l_cont n).measurable.add (bump_meas n))
      (fun x => add_nonneg (by linarith [(l_bds n x).1]) (bump_nonneg n x))]
    have ib : Integrable (fun x => bump n x * φ x) (volume.restrict K) :=
      int_bdd _ ((bump_meas n).aestronglyMeasurable.mul φ.continuous.aestronglyMeasurable)
        (((n : ℝ) + 1) ^ 2 * ‖φ‖) fun x => by
          rw [abs_mul]
          apply mul_le_mul _ (by simpa using φ.norm_coe_le_norm x) (abs_nonneg _) (by positivity)
          rw [abs_of_nonneg (bump_nonneg n x)]
          unfold bump
          by_cases h : x ∈ B n <;> simp [h]; positivity
    rw [← integral_const_mul, ← integral_add, ← integral_add]
    · congr 1; funext x; simp only [l]; ring
    · exact (iφ φ).const_mul _ |>.add (ic φ 1 n)
    · exact ib
    · exact (iφ φ).const_mul _
    · exact ic φ 1 n
  simp_rw [e]
  rw [integral_add_measure ((iφ φ).smul_measure (by simp)) (φ.integrable _), integral_smul_measure,
    integral_dirac]
  have h := ((tendsto_const_nhds (x := 2 * ∫ x, φ x ∂(volume.restrict K))).add (rlK φ 1 one_pos)).add
    (bump_tendsto φ)
  convert h using 2
  simp


lemma ξ_meas (n : ℕ) : Measurable (ξ n) := by
  unfold ξ; exact ENNReal.measurable_ofReal.comp ((g_cont n).mul (l_cont n)).measurable
lemma lam_meas (n : ℕ) : Measurable (lam n) := by
  unfold lam; exact ENNReal.measurable_ofReal.comp ((l_cont n).measurable.add (bump_meas n))

lemma lb_pos (n : ℕ) (x) : 0 < l n x + bump n x := by
  linarith [(l_bds n x).1, bump_nonneg n x]

lemma r_eq (n : ℕ) (x) : (ξ n x / lam n x).toReal = g n x * l n x / (l n x + bump n x) := by
  unfold ξ lam
  rw [← ENNReal.ofReal_div_of_pos (lb_pos n x), ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (by linarith [(g_bds n x).1]) (by linarith [(l_bds n x).1]))
    (lb_pos n x).le

lemma r_sub (n : ℕ) (x) :
    |g n x * l n x / (l n x + bump n x) - g n x| ≤ (B n).indicator (fun _ => (1 : ℝ)) x := by
  have hg := g_bds n x
  have hl := l_bds n x
  have hb := bump_nonneg n x
  have hpos := lb_pos n x
  have h1 : g n x * l n x / (l n x + bump n x) ≤ g n x := by
    rw [div_le_iff₀ hpos]; nlinarith
  have h0 : 0 ≤ g n x * l n x / (l n x + bump n x) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hpos.le
  by_cases h : x ∈ B n
  · rw [Set.indicator_of_mem h, abs_of_nonpos (by linarith)]; linarith
  · have hb0 : bump n x = 0 := by simp [bump, h]
    rw [Set.indicator_of_notMem h, hb0, add_zero, mul_div_assoc, div_self (by linarith), mul_one,
      sub_self, abs_zero]

lemma W3 (φ : BoundedContinuousFunction (ℝ × ℝ) ℝ) :
    Tendsto (fun n => ∫ x, φ x ∂((volume.restrict K).withDensity (fun x => ξ n x / lam n x))) atTop
      (𝓝 (∫ x, φ x ∂((1 / 2 : ENNReal) • volume.restrict K))) := by
  set E : ℕ → ℝ := fun n => ∫ x, (g n x * l n x / (l n x + bump n x) - g n x) * φ x ∂(volume.restrict K)
  have iE : ∀ n, Integrable (fun x => (g n x * l n x / (l n x + bump n x) - g n x) * φ x)
      (volume.restrict K) := fun n =>
    int_bdd _ (((((g_cont n).mul (l_cont n)).measurable.div ((l_cont n).measurable.add
      (bump_meas n))).sub (g_cont n).measurable).aestronglyMeasurable.mul
      φ.continuous.aestronglyMeasurable) ‖φ‖ fun x => by
        rw [abs_mul]
        have := r_sub n x
        have h2 : (B n).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
          by_cases h : x ∈ B n <;> simp [h]
        calc _ ≤ 1 * ‖φ‖ := mul_le_mul (this.trans h2) (by simpa using φ.norm_coe_le_norm x)
              (abs_nonneg _) zero_le_one
          _ = ‖φ‖ := one_mul _
  have e : ∀ n, ∫ x, φ x ∂((volume.restrict K).withDensity (fun x => ξ n x / lam n x)) =
      1 / 2 * ∫ x, φ x ∂(volume.restrict K) + 1 / 4 * ∫ x, c 1 n x * φ x ∂(volume.restrict K) + E n := by
    intro n
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ξ n x / lam n x)
      ((ξ_meas n).div (lam_meas n))
      (Eventually.of_forall fun x => ENNReal.div_lt_top (by simp [ξ])
        (by simp [lam, lb_pos n x]))]
    simp only [smul_eq_mul, r_eq]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add, ← integral_add]
    · congr 1; funext x; simp only [g]; ring
    · exact (iφ φ).const_mul _ |>.add ((ic φ 1 n).const_mul _)
    · exact iE n
    · exact (iφ φ).const_mul _
    · exact (ic φ 1 n).const_mul _
  have hE : Tendsto E atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n : ℕ => ‖φ‖ * (1 / ((n : ℝ) + 1)) ^ 2)
    · intro n
      have hb : ‖E n‖ ≤ ∫ x, (B n).indicator (fun _ => ‖φ‖) x ∂(volume.restrict K) := by
        apply norm_integral_le_of_norm_le
        · exact (integrable_const ‖φ‖).indicator (B_meas n)
        · refine Eventually.of_forall fun x => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have := r_sub n x
          by_cases h : x ∈ B n
          · rw [Set.indicator_of_mem h] at this ⊢
            calc _ ≤ 1 * ‖φ‖ := mul_le_mul this (by simpa using φ.norm_coe_le_norm x)
                  (abs_nonneg _) zero_le_one
              _ = ‖φ‖ := one_mul _
          · rw [Set.indicator_of_notMem h] at this ⊢
            have : |g n x * l n x / (l n x + bump n x) - g n x| = 0 := le_antisymm this (abs_nonneg _)
            rw [this, zero_mul]
      refine hb.trans (le_of_eq ?_)
      rw [integral_indicator_const _ (B_meas n), smul_eq_mul, measureReal_def,
        Measure.restrict_apply (B_meas n), Set.inter_eq_left.2 (B_sub n), ← measureReal_def,
        volB_real]
      field_simp
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul ‖φ‖
      simpa using this
  simp_rw [e]
  rw [integral_smul_measure]
  have h := ((tendsto_const_nhds (x := 1 / 2 * ∫ x, φ x ∂(volume.restrict K))).add
    ((rlK φ 1 one_pos).const_mul (1 / 4))).add hE
  convert h using 2
  simp only [smul_eq_mul, add_zero, mul_zero]
  congr 1
  rw [ENNReal.toReal_div]; norm_num

end W234

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_365225.main := by
  intro h
  have hK : IsCompact W234.K := W234.K_compact
  have h0K : (0 : ℝ × ℝ) ∈ W234.K := Set.left_mem_Icc.2 zero_le_one
  set μ : Measure (ℝ × ℝ) := volume.restrict W234.K with hμ
  have hμc : μ W234.Kᶜ = 0 := by
    rw [hμ, Measure.restrict_apply hK.measurableSet.compl, Set.compl_inter_self, measure_empty]
  have hfin : ∀ c : ENNReal, c ≠ ⊤ → IsFiniteMeasure (c • μ) := fun c hc =>
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have hμ0 : μ {0} = 0 := by
    rw [hμ, Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton _)
  have hac : μ ≪ (2 : ENNReal) • μ + Measure.dirac 0 :=
    (Measure.absolutelyContinuous_smul (by norm_num)).add_right _
  have hac2 : (9 / 8 : ENNReal) • μ ≪ (2 : ENNReal) • μ + Measure.dirac 0 :=
    Measure.smul_absolutelyContinuous.trans hac
  have key := h W234.K W234.ξ W234.lam ((9 / 8 : ENNReal) • μ) ((2 : ENNReal) • μ + Measure.dirac 0)
    ((1 / 2 : ENNReal) • μ) hK W234.ξ_meas W234.lam_meas ?_ (hfin _ (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne)
    (by have := hfin 2 (by norm_num); infer_instance) (hfin _ (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne)
    (by rw [Measure.smul_apply, hμc, smul_zero])
    (by rw [Measure.add_apply, Measure.smul_apply, hμc, smul_zero, zero_add,
          Measure.dirac_apply' _ hK.measurableSet.compl]; simp [h0K])
    (by rw [Measure.smul_apply, hμc, smul_zero])
    W234.W1 W234.W2 W234.W3 ?_ hac hac2
  · set r := ((9 / 8 : ENNReal) • μ).rnDeriv ((2 : ENNReal) • μ + Measure.dirac 0)
    have := hfin (9 / 8) (ENNReal.div_lt_top (by norm_num) (by norm_num)).ne
    have := hfin 2 (by norm_num)
    have hΞ := Measure.withDensity_rnDeriv_eq _ _ hac2
    set S : Set (ℝ × ℝ) := W234.K \ {0}
    have hS : MeasurableSet S := hK.measurableSet.diff (measurableSet_singleton _)
    have hμS : μ S = 1 := by
      rw [hμ, Measure.restrict_apply hS, Set.inter_eq_left.2 Set.sdiff_subset,
        measure_sdiff_null (measure_singleton _), W234.vol_K]
    have h1 := congrArg (fun ν : Measure (ℝ × ℝ) => ν S) hΞ
    have h2 := congrArg (fun ν : Measure (ℝ × ℝ) => ν S) key
    have hd : (Measure.dirac (0 : ℝ × ℝ)).restrict S = 0 :=
      Measure.restrict_eq_zero.2 (by rw [Measure.dirac_apply' _ hS]; simp [S])
    rw [withDensity_apply _ hS, Measure.restrict_add, lintegral_add_measure,
      Measure.restrict_smul, lintegral_smul_measure,
      hd, lintegral_zero_measure,
      add_zero, Measure.smul_apply, hμS] at h1
    rw [← hμ] at h2
    rw [Measure.smul_apply, hμS, withDensity_apply _ hS] at h2
    rw [← h2] at h1
    have h3 : (2 : ENNReal) • ((1 / 2 : ENNReal) • (1 : ENNReal)) = (9 / 8 : ENNReal) • 1 := h1
    have h4 := congrArg ENNReal.toReal h3
    simp only [smul_eq_mul, mul_one, ENNReal.toReal_mul, ENNReal.toReal_div] at h4
    norm_num at h4
  · intro n x _
    refine ⟨ENNReal.ofReal_pos.2 (mul_pos (by linarith [(W234.g_bds n x).1])
      (by linarith [(W234.l_bds n x).1])), ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_lt_top⟩
    have := W234.g_bds n x; have := W234.l_bds n x; have := W234.bump_nonneg n x
    nlinarith
  · intro hc
    have := hc hμ0
    rw [Measure.add_apply, Measure.dirac_apply' _ (measurableSet_singleton _)] at this
    simp at this
