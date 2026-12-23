import OMAStatements.S_mo_392118

open OMA.S_mo_392118
open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal Topology
namespace OMA.P_mo_392118

noncomputable def b (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * (n + 1 : ℝ)), 1 / (n + 1 : ℝ), by positivity, by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) n]⟩
noncomputable def u (n : ℕ) (x : ℝ) := b n x * Real.exp (x^2 / 2)
noncomputable def v : ContDiffBump (2 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
noncomputable def f (n : ℕ) (x : ℝ) := x * u n x - deriv (u n) x
noncomputable def g (s : ℝ) (y : ℝ) := Real.exp ((s*y - s^2/2)/2) * v y
noncomputable def a (x : ℝ) : ℝ := if 0 < x then 1 else -1
noncomputable abbrev m := gaussianReal 0 1
noncomputable def c := (Real.sqrt (2 * Real.pi))⁻¹

lemma u_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) := by
  unfold u
  exact (b n).contDiff.mul (by fun_prop)
lemma u_compact (n : ℕ) : HasCompactSupport (u n) :=
  (b n).hasCompactSupport.mul_right
lemma f_cont (n : ℕ) : Continuous (f n) :=
  (continuous_id.mul (u_smooth n).continuous).sub ((u_smooth n).continuous_deriv (by simp))
lemma f_compact (n : ℕ) : HasCompactSupport (f n) :=
  (u_compact n).mul_left.sub (u_compact n).deriv
lemma g_cont (s : ℝ) : Continuous (g s) := by
  unfold g
  exact (by fun_prop : Continuous (fun y : ℝ => Real.exp ((s*y-s^2/2)/2))).mul v.continuous
lemma g_compact (s : ℝ) : HasCompactSupport (g s) := v.hasCompactSupport.mul_left

lemma density (n : ℕ) (x : ℝ) :
    gaussianPDFReal 0 1 x * f n x = -c * deriv (b n) x := by
  have he : HasDerivAt (fun x : ℝ => x^2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1 <;> try rfl
    change x = (2 : ℝ) * x ^ 1 / 2
    ring
  have hb := ((b n).contDiff (n := 1)).differentiable (by simp) x
  have hd := hb.hasDerivAt.mul he.exp
  change HasDerivAt (u n) _ x at hd
  rw [f, hd.deriv]
  simp only [u, gaussianPDFReal, c, sub_zero, NNReal.coe_one, mul_one]
  rw [show -(x ^ 2) / 2 = -(x ^ 2 / 2) by ring, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

lemma half (n : ℕ) :
    (∫ x, (Ioi 0).indicator (f n) x ∂m) = c ∧
    (∫ x, (Iic 0).indicator (f n) x ∂m) = -c := by
  have hzero : b n 0 = 1 := (b n).one_of_mem_closedBall (by simp [(b n).rIn_pos.le])
  constructor
  · unfold m
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    have hh : (fun x => gaussianPDFReal 0 1 x • (Ioi 0).indicator (f n) x) =
        (Ioi 0).indicator (fun x => -c * deriv (b n) x) := by
      ext x
      by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx, density]
    rw [hh, integral_indicator measurableSet_Ioi, integral_const_mul,
      (b n).hasCompactSupport.integral_Ioi_deriv_eq (b n).contDiff, hzero]
    ring
  · unfold m
    rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
    have hh : (fun x => gaussianPDFReal 0 1 x • (Iic 0).indicator (f n) x) =
        (Iic 0).indicator (fun x => -c * deriv (b n) x) := by
      ext x
      by_cases hx : x ∈ Iic (0 : ℝ) <;> simp [hx, density]
    rw [hh, integral_indicator measurableSet_Iic, integral_const_mul,
      (b n).hasCompactSupport.integral_Iic_deriv_eq (b n).contDiff, hzero, mul_one]

lemma g_gap : 0 < (∫ y, g 1 y ∂m) - (∫ y, g (-1) y ∂m) := by
  rw [← integral_sub ((g_cont 1).integrable_of_hasCompactSupport (g_compact 1))
    ((g_cont (-1)).integrable_of_hasCompactSupport (g_compact (-1)))]
  unfold m
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  let h : ℝ → ℝ := fun y => gaussianPDFReal 0 1 y * (g 1 y - g (-1) y)
  change 0 < ∫ y, h y
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 2)
  · exact (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal 0 1)).mul ((g_cont 1).sub (g_cont (-1)))
  · exact ((g_compact 1).sub (g_compact (-1))).mul_left
  · intro y
    apply mul_nonneg (gaussianPDFReal_nonneg _ _ _)
    by_cases hy : 0 < y
    · unfold g
      apply sub_nonneg.mpr
      apply mul_le_mul_of_nonneg_right _ v.nonneg
      apply Real.exp_le_exp.mpr
      nlinarith
    · have hv : v y = 0 := v.zero_of_le_dist (by change 1 ≤ dist y 2; rw [Real.dist_eq]; rw [abs_of_nonpos (by linarith)]; linarith)
      simp [g, hv]
  · have hv : v 2 = 1 := v.one_of_mem_closedBall (by simp [v])
    have he : Real.exp (((-1 : ℝ)*2-(-1)^2/2)/2) < Real.exp ((1*2-1^2/2)/2) :=
      Real.exp_lt_exp.mpr (by norm_num)
    exact (mul_pos (gaussianPDFReal_pos 0 1 2 (by norm_num)) (by simpa [g, hv] using sub_pos.mpr he)).ne'

lemma u_bound (n : ℕ) (x : ℝ) : ‖u n x‖ ≤ Real.exp (1/2) := by
  by_cases hx : b n x = 0
  · simp [u, hx, Real.exp_nonneg]
  · have hh : |x| < (b n).rOut := by
      have hm : x ∈ Function.support (b n) := hx
      rw [(b n).support_eq] at hm
      simpa [Metric.mem_ball, Real.dist_eq] using hm
    have hr : (b n).rOut ≤ 1 := by
      change 1 / ((n : ℝ) + 1) ≤ 1
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq : x^2 ≤ 1 := by
      have := abs_lt.mp (hh.trans_le hr)
      nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
    unfold u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (b n).nonneg (Real.exp_nonneg _))]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) (b n).le_one |>.trans (Real.exp_le_exp.mpr (by linarith))

end OMA.P_mo_392118
open OMA.P_mo_392118
set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_392118.main := by
  intro Ω _ P _ B hB
  classical
  have h := hB.toIsPreBrownianReal
  have hx : HasLaw (B 1) m P := h.hasLaw_eval 1
  have hy : HasLaw (B 2 - B 1) m P := by
    have hv : nndist (2 : ℝ≥0) 1 = 1 := by
      apply NNReal.eq
      rw [← dist_nndist]
      change |((2 : ℝ≥0) : ℝ) - ((1 : ℝ≥0) : ℝ)| = ((1 : ℝ≥0) : ℝ)
      norm_num
    have hs := h.hasLaw_sub 2 1
    change HasLaw (B 2 - B 1) (gaussianReal 0 (nndist (2 : ℝ≥0) 1)) P at hs
    rw [hv] at hs
    exact hs
  have hi := h.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := 1) (t := 2)
    (by norm_num) (by norm_num) h.eval_zero_ae_eq_zero
  have hj := hi.hasLaw_prod hx hy
  have ha : Measurable a := measurable_const.ite measurableSet_Ioi measurable_const
  have hab (x : ℝ) : |a x| ≤ 1 := by unfold a; split <;> norm_num
  refine ⟨a, ha, hab, ?_, ?_⟩
  · have heq : (fun w => Real.exp (a (B 1 w)^2/2)) = fun _ => Real.exp (1/2) := by
      ext w; unfold a; split <;> norm_num
    rw [heq]; exact integrable_const _
  rintro ⟨G, hG, hweak⟩
  let F (n : ℕ) (w : Ω) := G w * u n (B 1 w) * v (B 2 w - B 1 w)
  have hval (n : ℕ) : ∫ w, F n w ∂P = c * ((∫ y, g 1 y ∂m) - (∫ y, g (-1) y ∂m)) := by
    have hw := hweak (u n) v (u_smooth n) (u_compact n) v.contDiff v.hasCompactSupport
    change (∫ w, F n w ∂P) = _ at hw
    rw [hw]
    let p := fun z : ℝ × ℝ => (Ioi 0).indicator (f n) z.1 * g 1 z.2
    let q := fun z : ℝ × ℝ => (Iic 0).indicator (f n) z.1 * g (-1) z.2
    have hp : Measurable p := ((f_cont n).measurable.indicator measurableSet_Ioi).comp measurable_fst |>.mul ((g_cont 1).measurable.comp measurable_snd)
    have hq : Measurable q := ((f_cont n).measurable.indicator measurableSet_Iic).comp measurable_fst |>.mul ((g_cont (-1)).measurable.comp measurable_snd)
    have he : (fun w => stochasticRoot a B w * (B 1 w * u n (B 1 w) - deriv (u n) (B 1 w)) * v (B 2 w-B 1 w)) =
        (fun z => p z + q z) ∘ (fun w => (B 1 w, (B 2 - B 1) w)) := by
      ext w
      by_cases hw : 0 < B 1 w
      · simp [p, q, f, g, a, stochasticRoot, hw, not_le.mpr hw]
        ring
      · simp [p, q, f, g, a, stochasticRoot, hw, le_of_not_gt hw]
        ring
    rw [he, hj.integral_comp (f := fun z => p z + q z) (hp.add hq).aestronglyMeasurable]
    have hfi : Integrable (f n) m := (f_cont n).integrable_of_hasCompactSupport (f_compact n)
    rw [integral_add ((hfi.indicator measurableSet_Ioi).mul_prod ((g_cont 1).integrable_of_hasCompactSupport (g_compact 1)))
      ((hfi.indicator measurableSet_Iic).mul_prod ((g_cont (-1)).integrable_of_hasCompactSupport (g_compact (-1))))]
    rw [integral_prod_mul, integral_prod_mul, (half n).1, (half n).2]
    ring
  have hnz : ∀ᵐ w ∂P, B 1 w ≠ 0 := by
    apply (ae_map_iff hx.aemeasurable (measurableSet_singleton 0).compl).mp
    rw [hx.map_eq]
    exact (gaussianReal_absolutelyContinuous 0 (by norm_num : (1 : ℝ≥0) ≠ 0)).ae_le (volume.ae_ne (0 : ℝ))
  have ht : Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (F := F) (f := fun _ => (0 : ℝ))
        (fun w => ‖G w‖ * Real.exp (1/2)) (by
          intro n
          exact (hG.aestronglyMeasurable.mul ((u_smooth n).continuous.measurable.comp_aemeasurable hx.aemeasurable).aestronglyMeasurable).mul
            (v.continuous.measurable.comp_aemeasurable hy.aemeasurable).aestronglyMeasurable)
        (hG.norm.mul_const _) (by
          intro n
          filter_upwards [] with w
          unfold F
          rw [norm_mul, norm_mul, Real.norm_eq_abs (v _), abs_of_nonneg v.nonneg]
          exact (mul_le_of_le_one_right (by positivity) v.le_one).trans
            (mul_le_mul_of_nonneg_left (u_bound n _) (norm_nonneg _))) (by
          filter_upwards [hnz] with w hw
          apply tendsto_const_nhds.congr'
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / |B 1 w|)
          filter_upwards [eventually_ge_atTop N] with n hn
          have hdist : (b n).rOut ≤ dist (B 1 w) 0 := by
            rw [Real.dist_eq, sub_zero]
            change 1 / ((n : ℝ) + 1) ≤ |B 1 w|
            rw [div_le_iff₀ (by positivity)]
            rw [div_lt_iff₀ (abs_pos.mpr hw)] at hN
            have hnn : (N : ℝ) ≤ n := by exact_mod_cast hn
            nlinarith [mul_nonneg (sub_nonneg.mpr hnn) (abs_nonneg (B 1 w))]
          simp [F, u, (b n).zero_of_le_dist hdist]))
  have hc : 0 < c := by unfold c; positivity
  have hh : 0 < c * ((∫ y, g 1 y ∂m) - (∫ y, g (-1) y ∂m)) := mul_pos hc g_gap
  simp_rw [hval] at ht
  exact hh.ne' (tendsto_nhds_unique tendsto_const_nhds ht)
