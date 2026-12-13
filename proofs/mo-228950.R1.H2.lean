import OMAReductions.R_mo_228950_R1
namespace M1
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
lemma intervalIntegrable_on_sub {f : ℝ → ℝ} {a b c d : ℝ}
    (hf : IntegrableOn f (Set.Icc a b) volume) (hc : c ∈ Set.Icc a b) (hd : d ∈ Set.Icc a b) :
    IntervalIntegrable f volume c d :=
  (hf.mono_set (Set.uIcc_subset_Icc hc hd)).intervalIntegrable
lemma continuousOn_primitive_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Icc a b) volume) :
    ContinuousOn (fun y => ∫ z in a..y, f z) (Set.Icc a b) := by
  have hu : IntegrableOn f (Set.uIcc a b) volume := by rwa [Set.uIcc_of_le hab]
  simpa [Set.uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval hu
lemma exists_continuous_approx_L1 {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_int : IntegrableOn g (Set.Icc a b) volume) :
    ∃ seq : ℕ → ℝ → ℝ,
      (∀ n, Continuous (seq n)) ∧
      Tendsto (fun n => ∫ y in a..b, |seq n y - g y|) atTop (𝓝 0) := by
  have hind : Integrable (Set.indicator (Set.Icc a b) g) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hg_int
  have hex : ∀ n : ℕ, ∃ f : ℝ → ℝ, Continuous f ∧
      (∫ y in a..b, |f y - g y|) ≤ (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨f, _, hle, hf_cont, hf_int⟩ := hind.exists_hasCompactSupport_integral_sub_le hε
    refine ⟨f, hf_cont, ?_⟩
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    have hint1 : IntegrableOn (fun y => |f y - g y|) (Set.Icc a b) volume :=
      (hf_cont.continuousOn.integrableOn_Icc.sub hg_int).abs
    have hint2 : Integrable (fun y => ‖Set.indicator (Set.Icc a b) g y - f y‖) volume :=
      (hind.sub hf_int).norm
    have h1 : (∫ y in Set.Icc a b, |f y - g y|) ≤
        ∫ y in Set.Icc a b, ‖Set.indicator (Set.Icc a b) g y - f y‖ := by
      refine setIntegral_mono_on hint1 hint2.integrableOn measurableSet_Icc fun y hy => ?_
      rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_sub_comm]
    have h2 : (∫ y in Set.Icc a b, ‖Set.indicator (Set.Icc a b) g y - f y‖) ≤
        ∫ y, ‖Set.indicator (Set.Icc a b) g y - f y‖ :=
      setIntegral_le_integral hint2 (ae_of_all _ fun _ => norm_nonneg _)
    exact le_trans (le_trans h1 h2) hle
  choose seq hcont hbound using hex
  refine ⟨seq, hcont, ?_⟩
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _)
    hbound (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
lemma exists_continuous_nonneg_approx_L1 {m : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc a b) volume) :
    ∃ seq : ℕ → ℝ → ℝ,
      (∀ n, Continuous (seq n)) ∧
      (∀ n y, 0 ≤ seq n y) ∧
      Tendsto (fun n => ∫ y in a..b, |seq n y - m y|) atTop (𝓝 0) := by
  obtain ⟨seq0, hcont0, htend0⟩ := exists_continuous_approx_L1 hab hm_int
  refine ⟨fun n y => max (seq0 n y) 0, fun n => (hcont0 n).max continuous_const,
    fun _ _ => le_max_right _ _, ?_⟩
  refine squeeze_zero (fun n => intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _)
    (fun n => ?_) htend0
  have hint1 : IntervalIntegrable (fun y => |max (seq0 n y) 0 - m y|) volume a b :=
    intervalIntegrable_on_sub
      ((((hcont0 n).max continuous_const).continuousOn.integrableOn_Icc.sub hm_int).abs)
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have hint2 : IntervalIntegrable (fun y => |seq0 n y - m y|) volume a b :=
    intervalIntegrable_on_sub
      (((hcont0 n).continuousOn.integrableOn_Icc.sub hm_int).abs)
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  refine intervalIntegral.integral_mono_on hab hint1 hint2 fun y _ => ?_
  dsimp only
  have hmy : 0 ≤ m y := hm_nonneg y
  by_cases hgy : 0 ≤ seq0 n y
  · rw [max_eq_left hgy]
  · push Not at hgy
    rw [max_eq_right hgy.le, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
lemma abs_exp_sub_exp_le {M u v : ℝ} (hu : u ≤ M) (hv : v ≤ M) :
    |Real.exp u - Real.exp v| ≤ Real.exp M * |u - v| := by
  have haux : ∀ x y : ℝ, x ≤ y → y ≤ M → Real.exp y - Real.exp x ≤ Real.exp M * (y - x) := by
    intro x y hxy hyM
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · obtain ⟨c, ⟨_, hcy⟩, hc⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
        (fun t _ => Real.continuous_exp.continuousWithinAt)
        (fun t _ => Real.hasDerivAt_exp t)
      have hne : y - x ≠ 0 := sub_ne_zero.mpr hlt.ne'
      have hdiff : Real.exp y - Real.exp x = Real.exp c * (y - x) := by
        rw [eq_div_iff hne] at hc; linarith
      rw [hdiff]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_trans hcy.le hyM)) (sub_nonneg.mpr hxy)
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact haux u v huv hv
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
      abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact haux v u hvu hu
lemma integral_mul_exp_antideriv_continuous {m : ℝ → ℝ} {a y K : ℝ}
    (hm : Continuous m) (hK : 0 < K) :
    (∫ z in a..y, m z * Real.exp (K * ∫ t in a..z, m t)) =
      (Real.exp (K * ∫ t in a..y, m t) - 1) / K := by
  let F : ℝ → ℝ := fun z => ∫ t in a..z, m t
  have hF_deriv : ∀ z, HasDerivAt F (m z) z := fun z =>
    intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable a z)
      (hm.stronglyMeasurableAtFilter volume (𝓝 z)) hm.continuousAt
  have hG_deriv : ∀ z, HasDerivAt (fun w => Real.exp (K * F w) / K) (m z * Real.exp (K * F z)) z := by
    intro z
    have h1 : HasDerivAt (fun w => K * F w) (K * m z) z := (hF_deriv z).const_mul K
    have h2 : HasDerivAt (fun w => Real.exp (K * F w)) (Real.exp (K * F z) * (K * m z)) z := h1.exp
    have h3 : HasDerivAt (fun w => Real.exp (K * F w) / K)
        ((Real.exp (K * F z) * (K * m z)) / K) z := h2.div_const K
    have heq : (Real.exp (K * F z) * (K * m z)) / K = m z * Real.exp (K * F z) := by
      field_simp [hK.ne']
    rwa [heq] at h3
  have hcont_int : Continuous (fun z => m z * Real.exp (K * F z)) :=
    hm.mul (Real.continuous_exp.comp (continuous_const.mul
      (intervalIntegral.continuous_primitive (fun x w => hm.intervalIntegrable x w) a)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hG_deriv z) (hcont_int.intervalIntegrable a y)
  have hFa : F a = 0 := intervalIntegral.integral_same
  rw [hftc, hFa, mul_zero, Real.exp_zero, sub_div]
lemma integral_mul_exp_antideriv_eq {m : ℝ → ℝ} {a b K : ℝ} (hab : a ≤ b) (hK : 0 < K)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc a b) volume)
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    (∫ z in a..y, m z * Real.exp (K * ∫ t in a..z, m t)) =
      (Real.exp (K * ∫ t in a..y, m t) - 1) / K := by
  obtain ⟨seq, hcont, hnn, htend⟩ := exists_continuous_nonneg_approx_L1 hab hm_nonneg hm_int
  let F : ℝ → ℝ := fun z => ∫ t in a..z, m t
  let Fn : ℕ → ℝ → ℝ := fun n z => ∫ t in a..z, seq n t
  let D : ℕ → ℝ := fun n => ∫ t in a..b, |seq n t - m t|
  have hF_le : ∀ z ∈ Set.Icc a b, F z ≤ F b := by
    intro z hz
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hz)
      (intervalIntegrable_on_sub hm_int hz (Set.right_mem_Icc.mpr hab))
    have hnn_zb : 0 ≤ ∫ t in z..b, m t :=
      intervalIntegral.integral_nonneg hz.2 fun t _ => hm_nonneg t
    change F z ≤ F b
    linarith [h1]
  have hFn_diff : ∀ n, ∀ z ∈ Set.Icc a b, |Fn n z - F z| ≤ D n := by
    intro n z hz
    have hint_diff : IntervalIntegrable (fun t => seq n t - m t) volume a z :=
      ((hcont n).intervalIntegrable a z).sub
        (intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hz)
    have hsub : Fn n z - F z = ∫ t in a..z, (seq n t - m t) :=
      (intervalIntegral.integral_sub ((hcont n).intervalIntegrable a z)
        (intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hz)).symm
    rw [hsub]
    calc |∫ t in a..z, (seq n t - m t)|
        ≤ ∫ t in a..z, |seq n t - m t| :=
          intervalIntegral.abs_integral_le_integral_abs hz.1
      _ ≤ ∫ t in a..b, |seq n t - m t| := by
          have hint_abs_az : IntervalIntegrable (fun t => |seq n t - m t|) volume a z :=
            hint_diff.abs
          have hint_abs_zb : IntervalIntegrable (fun t => |seq n t - m t|) volume z b :=
            (((hcont n).intervalIntegrable z b).sub
              (intervalIntegrable_on_sub hm_int hz (Set.right_mem_Icc.mpr hab))).abs
          have hadd := intervalIntegral.integral_add_adjacent_intervals hint_abs_az hint_abs_zb
          have hnn_zb : 0 ≤ ∫ t in z..b, |seq n t - m t| :=
            intervalIntegral.integral_nonneg hz.2 fun _ _ => abs_nonneg _
          linarith
  have hF_cont : ContinuousOn F (Set.Icc a b) := continuousOn_primitive_Icc hab hm_int
  have hint_rhs : IntervalIntegrable (fun z => m z * Real.exp (K * F z)) volume a y := by
    have hbdd : ContinuousOn (fun z => Real.exp (K * F z)) (Set.Icc a b) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hF_cont)
    exact intervalIntegrable_on_sub (hm_int.mul_continuousOn hbdd isCompact_Icc)
      (Set.left_mem_Icc.mpr hab) hy
  have hLHS_tend : Tendsto (fun n => ∫ z in a..y, seq n z * Real.exp (K * Fn n z)) atTop
      (𝓝 (∫ z in a..y, m z * Real.exp (K * F z))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := K * (F b + 1)
    let C : ℝ := Real.exp M + K * Real.exp M * F b
    have hCpos : 0 < C := by
      have hFb_nn : 0 ≤ F b := intervalIntegral.integral_nonneg hab fun t _ => hm_nonneg t
      have h1 : 0 < Real.exp M := Real.exp_pos M
      have h2 : 0 ≤ K * Real.exp M * F b := by positivity
      linarith
    have hδ : 0 < min 1 (ε / (2 * C)) := lt_min one_pos (by positivity)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (min 1 (ε / (2 * C))) hδ
    refine ⟨N, fun n hn => ?_⟩
    have hDn_lt : D n < min 1 (ε / (2 * C)) := by
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _)] at h
      exact h
    have hDn_le1 : D n ≤ 1 := le_trans hDn_lt.le (min_le_left _ _)
    have hFn_cont : Continuous (fun z => seq n z * Real.exp (K * Fn n z)) :=
      (hcont n).mul (Real.continuous_exp.comp (continuous_const.mul
        (intervalIntegral.continuous_primitive (fun x w => (hcont n).intervalIntegrable x w) a)))
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hFn_cont.intervalIntegrable a y) hint_rhs]
    have hpt : ∀ z ∈ Set.Icc a y,
        |seq n z * Real.exp (K * Fn n z) - m z * Real.exp (K * F z)| ≤
          |seq n z - m z| * Real.exp M + m z * (K * Real.exp M * D n) := by
      intro z hz
      have hzab : z ∈ Set.Icc a b := ⟨hz.1, le_trans hz.2 hy.2⟩
      have hFz_le : K * F z ≤ M := by
        have := hF_le z hzab
        nlinarith [hK]
      have hFnz_le : K * Fn n z ≤ M := by
        have h1 := hFn_diff n z hzab
        have h2 := (abs_le.mp h1).2
        have h3 := hF_le z hzab
        nlinarith [hK]
      have hexp_le : Real.exp (K * Fn n z) ≤ Real.exp M := Real.exp_le_exp.mpr hFnz_le
      have hexp_diff : |Real.exp (K * Fn n z) - Real.exp (K * F z)| ≤ K * Real.exp M * D n := by
        have h1 := abs_exp_sub_exp_le hFnz_le hFz_le
        have h2 : |K * Fn n z - K * F z| = K * |Fn n z - F z| := by
          rw [← mul_sub, abs_mul, abs_of_pos hK]
        rw [h2] at h1
        have h3 := hFn_diff n z hzab
        have h4 : Real.exp M * (K * |Fn n z - F z|) ≤ Real.exp M * (K * D n) := by
          have : 0 ≤ Real.exp M * K := by positivity
          nlinarith
        linarith
      have hsplit : seq n z * Real.exp (K * Fn n z) - m z * Real.exp (K * F z) =
          (seq n z - m z) * Real.exp (K * Fn n z) +
            m z * (Real.exp (K * Fn n z) - Real.exp (K * F z)) := by ring
      rw [hsplit]
      have hmz_nn : 0 ≤ m z := hm_nonneg z
      calc |(seq n z - m z) * Real.exp (K * Fn n z) +
              m z * (Real.exp (K * Fn n z) - Real.exp (K * F z))|
          ≤ |(seq n z - m z) * Real.exp (K * Fn n z)| +
              |m z * (Real.exp (K * Fn n z) - Real.exp (K * F z))| := abs_add_le _ _
        _ = |seq n z - m z| * Real.exp (K * Fn n z) +
              m z * |Real.exp (K * Fn n z) - Real.exp (K * F z)| := by
              rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hmz_nn]
        _ ≤ |seq n z - m z| * Real.exp M + m z * (K * Real.exp M * D n) := by
              exact add_le_add
                (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hexp_diff hmz_nn)
    have hint_diff : IntervalIntegrable
        (fun z => |seq n z * Real.exp (K * Fn n z) - m z * Real.exp (K * F z)|) volume a y :=
      ((hFn_cont.intervalIntegrable a y).sub hint_rhs).abs
    have hint_dom1 : IntervalIntegrable (fun z => |seq n z - m z| * Real.exp M) volume a y :=
      ((((hcont n).intervalIntegrable a y).sub
        (intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hy)).abs).mul_const _
    have hint_dom2 : IntervalIntegrable (fun z => m z * (K * Real.exp M * D n)) volume a y :=
      (intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hy).mul_const _
    have hbound : |∫ z in a..y, (seq n z * Real.exp (K * Fn n z) - m z * Real.exp (K * F z))| ≤
        D n * C := by
      calc |∫ z in a..y, (seq n z * Real.exp (K * Fn n z) - m z * Real.exp (K * F z))|
          ≤ ∫ z in a..y, |seq n z * Real.exp (K * Fn n z) - m z * Real.exp (K * F z)| :=
            intervalIntegral.abs_integral_le_integral_abs hy.1
        _ ≤ ∫ z in a..y, (|seq n z - m z| * Real.exp M + m z * (K * Real.exp M * D n)) :=
            intervalIntegral.integral_mono_on hy.1 hint_diff (hint_dom1.add hint_dom2) hpt
        _ = (∫ z in a..y, |seq n z - m z|) * Real.exp M + F y * (K * Real.exp M * D n) := by
            rw [intervalIntegral.integral_add hint_dom1 hint_dom2,
              intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
        _ ≤ D n * Real.exp M + F b * (K * Real.exp M * D n) := by
            have h1 : (∫ z in a..y, |seq n z - m z|) ≤ D n := by
              have hadd := intervalIntegral.integral_add_adjacent_intervals
                ((((hcont n).intervalIntegrable a y).sub
                  (intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hy)).abs)
                ((((hcont n).intervalIntegrable y b).sub
                  (intervalIntegrable_on_sub hm_int hy (Set.right_mem_Icc.mpr hab))).abs)
              have hnn_yb : 0 ≤ ∫ z in y..b, |seq n z - m z| :=
                intervalIntegral.integral_nonneg hy.2 fun _ _ => abs_nonneg _
              linarith
            have h2 := hF_le y hy
            have hDn_nn : 0 ≤ D n := intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
            have hKexp_nn : 0 ≤ K * Real.exp M * D n := by positivity
            nlinarith [Real.exp_pos M]
        _ = D n * C := by ring
    have hDn_lt2 : D n < ε / (2 * C) := lt_of_lt_of_le hDn_lt (min_le_right _ _)
    have hmul_lt : D n * C < ε / 2 := by
      have := mul_lt_mul_of_pos_right hDn_lt2 hCpos
      have heq : ε / (2 * C) * C = ε / 2 := by field_simp [hCpos.ne']
      linarith
    linarith
  have hRHS_tend : Tendsto (fun n => (Real.exp (K * Fn n y) - 1) / K) atTop
      (𝓝 ((Real.exp (K * F y) - 1) / K)) := by
    have hFny : Tendsto (fun n => Fn n y) atTop (𝓝 (F y)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have h := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _)] at h
      exact lt_of_le_of_lt (hFn_diff n y hy) h
    exact (((Real.continuous_exp.tendsto _).comp (hFny.const_mul K)).sub tendsto_const_nhds).div_const K
  have hEq : ∀ n, (∫ z in a..y, seq n z * Real.exp (K * Fn n z)) =
      (Real.exp (K * Fn n y) - 1) / K := fun n =>
    integral_mul_exp_antideriv_continuous (hcont n) hK
  exact tendsto_nhds_unique hLHS_tend (by simpa [hEq] using hRHS_tend)
lemma integral_integral_eq_integral_sub_mul_continuous {g : ℝ → ℝ} (hg : Continuous g) (a y : ℝ) :
    (∫ t in a..y, ∫ z in a..t, g z) = ∫ z in a..y, (y - z) * g z := by
  let G : ℝ → ℝ := fun t => ∫ z in a..t, g z
  let H : ℝ → ℝ := fun t => ∫ z in a..t, z * g z
  have hG_cont : Continuous G :=
    intervalIntegral.continuous_primitive (fun x w => hg.intervalIntegrable x w) a
  have hG_deriv : ∀ t, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt
  have hzg_cont : Continuous (fun z => z * g z) := continuous_id.mul hg
  have hH_deriv : ∀ t, HasDerivAt H (t * g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hzg_cont.intervalIntegrable a t)
      (hzg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hzg_cont.continuousAt
  have hR_deriv : ∀ t, HasDerivAt (fun w => w * G w - H w) (G t) t := by
    intro t
    have h1 : HasDerivAt (fun w => w * G w) (1 * G t + t * g t) t :=
      (hasDerivAt_id t).mul (hG_deriv t)
    have h2 : HasDerivAt (fun w => w * G w - H w) (1 * G t + t * g t - t * g t) t :=
      h1.sub (hH_deriv t)
    convert h2 using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hR_deriv t) (hG_cont.intervalIntegrable a y)
  have hGa : G a = 0 := intervalIntegral.integral_same
  have hHa : H a = 0 := intervalIntegral.integral_same
  rw [hftc, hGa, hHa, mul_zero, sub_zero, sub_zero]
  have hsplit : (fun z => (y - z) * g z) = fun z => y * g z - z * g z := by
    funext z; ring
  have h1 : IntervalIntegrable (fun z => y * g z) volume a y := (hg.const_mul y).intervalIntegrable a y
  have h2 : IntervalIntegrable (fun z => z * g z) volume a y := hzg_cont.intervalIntegrable a y
  rw [hsplit, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul]
lemma integral_integral_eq_integral_sub_mul {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg_int : IntegrableOn g (Set.Icc a b) volume) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    (∫ t in a..y, ∫ z in a..t, g z) = ∫ z in a..y, (y - z) * g z := by
  obtain ⟨seq, hcont, htend⟩ := exists_continuous_approx_L1 hab hg_int
  let D : ℕ → ℝ := fun n => ∫ z in a..b, |seq n z - g z|
  have hG_cont : ContinuousOn (fun t => ∫ z in a..t, g z) (Set.Icc a b) :=
    continuousOn_primitive_Icc hab hg_int
  have hLHS_int : IntervalIntegrable (fun t => ∫ z in a..t, g z) volume a y :=
    (hG_cont.mono (Set.Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1
  have hRHS_int : IntervalIntegrable (fun z => (y - z) * g z) volume a y := by
    have hc : ContinuousOn (fun z => y - z) (Set.Icc a b) :=
      (continuous_const.sub continuous_id).continuousOn
    exact intervalIntegrable_on_sub (hg_int.continuousOn_mul hc isCompact_Icc)
      (Set.left_mem_Icc.mpr hab) hy
  have hLHS_tend : Tendsto (fun n => ∫ t in a..y, ∫ z in a..t, seq n z) atTop
      (𝓝 (∫ t in a..y, ∫ z in a..t, g z)) := by
    have hdiff_le : ∀ n, |(∫ t in a..y, ∫ z in a..t, seq n z) - (∫ t in a..y, ∫ z in a..t, g z)| ≤
        (b - a) * D n := by
      intro n
      have hGn_cont : Continuous (fun t => ∫ z in a..t, seq n z) :=
        intervalIntegral.continuous_primitive (fun x w => (hcont n).intervalIntegrable x w) a
      rw [← intervalIntegral.integral_sub (hGn_cont.intervalIntegrable a y) hLHS_int]
      have hpt : ∀ t ∈ Set.Icc a y, |(∫ z in a..t, seq n z) - (∫ z in a..t, g z)| ≤ D n := by
        intro t ht
        have htab : t ∈ Set.Icc a b := ⟨ht.1, le_trans ht.2 hy.2⟩
        rw [← intervalIntegral.integral_sub ((hcont n).intervalIntegrable a t)
          (intervalIntegrable_on_sub hg_int (Set.left_mem_Icc.mpr hab) htab)]
        calc |∫ z in a..t, (seq n z - g z)|
            ≤ ∫ z in a..t, |seq n z - g z| := intervalIntegral.abs_integral_le_integral_abs ht.1
          _ ≤ D n := by
              have hadd := intervalIntegral.integral_add_adjacent_intervals
                ((((hcont n).intervalIntegrable a t).sub
                  (intervalIntegrable_on_sub hg_int (Set.left_mem_Icc.mpr hab) htab)).abs)
                ((((hcont n).intervalIntegrable t b).sub
                  (intervalIntegrable_on_sub hg_int htab (Set.right_mem_Icc.mpr hab))).abs)
              have hnn : 0 ≤ ∫ z in t..b, |seq n z - g z| :=
                intervalIntegral.integral_nonneg htab.2 fun _ _ => abs_nonneg _
              linarith
      calc |∫ t in a..y, ((∫ z in a..t, seq n z) - (∫ z in a..t, g z))|
          ≤ ∫ t in a..y, |(∫ z in a..t, seq n z) - (∫ z in a..t, g z)| :=
            intervalIntegral.abs_integral_le_integral_abs hy.1
        _ ≤ ∫ _ in a..y, D n :=
            intervalIntegral.integral_mono_on hy.1
              ((hGn_cont.intervalIntegrable a y).sub hLHS_int).abs
              intervalIntegrable_const hpt
        _ = (y - a) * D n := by simp
        _ ≤ (b - a) * D n := by
            have hDn_nn : 0 ≤ D n := intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
            nlinarith [hy.2]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hdiff_le n) ?_
    simpa using htend.const_mul (b - a)
  have hRHS_tend : Tendsto (fun n => ∫ z in a..y, (y - z) * seq n z) atTop
      (𝓝 (∫ z in a..y, (y - z) * g z)) := by
    have hdiff_le : ∀ n, |(∫ z in a..y, (y - z) * seq n z) - (∫ z in a..y, (y - z) * g z)| ≤
        (b - a) * D n := by
      intro n
      have hfn_int : IntervalIntegrable (fun z => (y - z) * seq n z) volume a y :=
        ((continuous_const.sub continuous_id).mul (hcont n)).intervalIntegrable a y
      rw [← intervalIntegral.integral_sub hfn_int hRHS_int]
      have hpt : ∀ z ∈ Set.Icc a y, |(y - z) * seq n z - (y - z) * g z| ≤ (b - a) * |seq n z - g z| := by
        intro z hz
        rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2)]
        have : y - z ≤ b - a := by linarith [hz.1, hy.2]
        exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
      calc |∫ z in a..y, ((y - z) * seq n z - (y - z) * g z)|
          ≤ ∫ z in a..y, |(y - z) * seq n z - (y - z) * g z| :=
            intervalIntegral.abs_integral_le_integral_abs hy.1
        _ ≤ ∫ z in a..y, (b - a) * |seq n z - g z| :=
            intervalIntegral.integral_mono_on hy.1 (hfn_int.sub hRHS_int).abs
              (((((hcont n).intervalIntegrable a y).sub
                (intervalIntegrable_on_sub hg_int (Set.left_mem_Icc.mpr hab) hy)).abs).const_mul _) hpt
        _ = (b - a) * ∫ z in a..y, |seq n z - g z| := intervalIntegral.integral_const_mul _ _
        _ ≤ (b - a) * D n := by
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              ((((hcont n).intervalIntegrable a y).sub
                (intervalIntegrable_on_sub hg_int (Set.left_mem_Icc.mpr hab) hy)).abs)
              ((((hcont n).intervalIntegrable y b).sub
                (intervalIntegrable_on_sub hg_int hy (Set.right_mem_Icc.mpr hab))).abs)
            have hnn : 0 ≤ ∫ z in y..b, |seq n z - g z| :=
              intervalIntegral.integral_nonneg hy.2 fun _ _ => abs_nonneg _
            nlinarith [sub_nonneg.mpr hab]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hdiff_le n) ?_
    simpa using htend.const_mul (b - a)
  have hEq : ∀ n, (∫ t in a..y, ∫ z in a..t, seq n z) = ∫ z in a..y, (y - z) * seq n z :=
    fun n => integral_integral_eq_integral_sub_mul_continuous (hcont n) a y
  exact tendsto_nhds_unique hLHS_tend (by simpa [hEq] using hRHS_tend)
def IsSLIVP (m : ℝ → ℝ) (a b α β : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc a b) ∧
  ∀ y ∈ Set.Icc a b, u y = α + β * (y - a) + 2 * ∫ z in a..y, (y - z) * m z * u z
def IsSLSolOn (m : ℝ → ℝ) (a b : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ α β : ℝ, IsSLIVP m a b α β u
lemma isSLIVP_mul_integrableOn {m u : ℝ → ℝ} {a b : ℝ}
    (hm_int : IntegrableOn m (Set.Icc a b) volume) (hu_cont : ContinuousOn u (Set.Icc a b)) :
    IntegrableOn (fun z => m z * u z) (Set.Icc a b) volume :=
  hm_int.mul_continuousOn hu_cont isCompact_Icc
lemma isSLIVP_kernel_integrableOn {m u : ℝ → ℝ} {a b y : ℝ}
    (hm_int : IntegrableOn m (Set.Icc a b) volume) (hu_cont : ContinuousOn u (Set.Icc a b)) :
    IntegrableOn (fun z => (y - z) * m z * u z) (Set.Icc a b) volume := by
  have hcont : ContinuousOn (fun z => (y - z) * u z) (Set.Icc a b) :=
    (continuous_const.sub continuous_id).continuousOn.mul hu_cont
  exact (hm_int.mul_continuousOn hcont isCompact_Icc).congr_fun (fun z _ => by ring) measurableSet_Icc
lemma isSLIVP_kernel_integrable {m u : ℝ → ℝ} {a b y : ℝ}
    (hm_int : IntegrableOn m (Set.Icc a b) volume) (hu_cont : ContinuousOn u (Set.Icc a b))
    (hab : a ≤ b) (hy : y ∈ Set.Icc a b) :
    IntervalIntegrable (fun z => (y - z) * m z * u z) volume a y :=
  intervalIntegrable_on_sub (isSLIVP_kernel_integrableOn hm_int hu_cont)
    (Set.left_mem_Icc.mpr hab) hy
lemma isSLIVP_at_left {m u : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hu : IsSLIVP m a b α β u) : u a = α := by
  have h := hu.2 a (Set.left_mem_Icc.mpr hab)
  simp at h
  exact h
lemma isSLIVP_eq_integral_deriv {m u : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hm_int : IntegrableOn m (Set.Icc a b) volume) (hu : IsSLIVP m a b α β u)
    {y : ℝ} (hy : y ∈ Set.Icc a b) :
    u y = α + ∫ t in a..y, (β + 2 * ∫ z in a..t, m z * u z) := by
  have hmu_int : IntegrableOn (fun z => m z * u z) (Set.Icc a b) volume :=
    isSLIVP_mul_integrableOn hm_int hu.1
  have hG_cont : ContinuousOn (fun t => ∫ z in a..t, m z * u z) (Set.Icc a b) :=
    continuousOn_primitive_Icc hab hmu_int
  have hG_int : IntervalIntegrable (fun t => ∫ z in a..t, m z * u z) volume a y :=
    (hG_cont.mono (Set.Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc hy.1
  rw [intervalIntegral.integral_add intervalIntegrable_const (hG_int.const_mul 2),
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (y - a) β,
    intervalIntegral.integral_const_mul, integral_integral_eq_integral_sub_mul hab hmu_int hy,
    ← add_assoc]
  have hEq : (fun z => (y - z) * (m z * u z)) = fun z => (y - z) * m z * u z := by
    funext z; ring
  rw [hEq]
  exact hu.2 y hy
lemma isSLIVP_hasDerivAt {m u : ℝ → ℝ} {a b α β : ℝ}
    (hm_int : IntegrableOn m (Set.Icc a b) volume) (hu : IsSLIVP m a b α β u)
    {y : ℝ} (hy : y ∈ Set.Ioo a b) :
    HasDerivAt u (β + 2 * ∫ z in a..y, m z * u z) y := by
  have hab : a ≤ b := le_trans hy.1.le hy.2.le
  have hmu_int : IntegrableOn (fun z => m z * u z) (Set.Icc a b) volume :=
    isSLIVP_mul_integrableOn hm_int hu.1
  let F : ℝ → ℝ := fun t => β + 2 * ∫ z in a..t, m z * u z
  have hF_cont : ContinuousOn F (Set.Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_primitive_Icc hab hmu_int))
  have hF_at : ContinuousAt F y := hF_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)
  have hF_sm : StronglyMeasurableAtFilter F (𝓝 y) volume :=
    (hF_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy
  have hF_int : IntervalIntegrable F volume a y :=
    (hF_cont.mono (Set.Icc_subset_Icc le_rfl hy.2.le)).intervalIntegrable_of_Icc hy.1.le
  have hderiv_int : HasDerivAt (fun w => α + ∫ t in a..w, F t) (F y) y := by
    have h1 := intervalIntegral.integral_hasDerivAt_right hF_int hF_sm hF_at
    simpa using h1.const_add α
  refine hderiv_int.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds hy.1 hy.2] with w hw
  exact isSLIVP_eq_integral_deriv hab hm_int hu hw
lemma sl_ivp_dist_le {m m' u v : ℝ → ℝ} {a b α β α' β' Mv : ℝ} (hab : a ≤ b)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc a b) volume)
    (hm'_int : IntegrableOn m' (Set.Icc a b) volume)
    (hu : IsSLIVP m a b α β u) (hv : IsSLIVP m' a b α' β' v)
    (hMv : ∀ y ∈ Set.Icc a b, |v y| ≤ Mv) (hMv_nn : 0 ≤ Mv) :
    ∀ y ∈ Set.Icc a b,
      |u y - v y| ≤
        2 * Real.exp ((4 * (b - a) + 1) * ∫ z in a..b, m z) *
          (|α - α'| + |β - β'| * (b - a) + 2 * (b - a) * Mv * ∫ z in a..b, |m z - m' z|) := by
  let K : ℝ := 4 * (b - a) + 1
  have hK : 0 < K := by linarith [sub_nonneg.mpr hab]
  let F : ℝ → ℝ := fun z => ∫ t in a..z, m t
  have hF_cont : ContinuousOn F (Set.Icc a b) := continuousOn_primitive_Icc hab hm_int
  have hF_nn : ∀ z ∈ Set.Icc a b, 0 ≤ F z := fun z hz =>
    intervalIntegral.integral_nonneg hz.1 fun t _ => hm_nonneg t
  have hF_le : ∀ z ∈ Set.Icc a b, F z ≤ F b := by
    intro z hz
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hz)
      (intervalIntegrable_on_sub hm_int hz (Set.right_mem_Icc.mpr hab))
    have hnn : 0 ≤ ∫ t in z..b, m t :=
      intervalIntegral.integral_nonneg hz.2 fun t _ => hm_nonneg t
    linarith [hadd]
  let E : ℝ := |α - α'| + |β - β'| * (b - a) + 2 * (b - a) * Mv * ∫ z in a..b, |m z - m' z|
  let W : ℝ → ℝ := fun z => Real.exp (-(K * F z)) * |u z - v z|
  have hW_cont : ContinuousOn W (Set.Icc a b) :=
    (Real.continuous_exp.comp_continuousOn (hF_cont.const_mul K).neg).mul (hu.1.sub hv.1).abs
  obtain ⟨y0, hy0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hW_cont
  let S : ℝ := W y0
  have hS_nn : 0 ≤ S := mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  have hstep : ∀ y ∈ Set.Icc a b, W y ≤ E + (1 / 2 : ℝ) * S := by
    intro y hy
    have huy := hu.2 y hy
    have hvy := hv.2 y hy
    have hint_u := isSLIVP_kernel_integrable hm_int hu.1 hab hy
    have hint_v := isSLIVP_kernel_integrable hm'_int hv.1 hab hy
    have hdiff_eq : u y - v y = (α - α') + (β - β') * (y - a) +
        2 * ∫ z in a..y, ((y - z) * m z * u z - (y - z) * m' z * v z) := by
      rw [huy, hvy, intervalIntegral.integral_sub hint_u hint_v]
      ring
    have hpt_diff : ∀ z ∈ Set.Icc a y,
        |(y - z) * m z * u z - (y - z) * m' z * v z| ≤
          (b - a) * Mv * |m z - m' z| + (b - a) * S * (m z * Real.exp (K * F z)) := by
      intro z hz
      have hzab : z ∈ Set.Icc a b := ⟨hz.1, le_trans hz.2 hy.2⟩
      have hyz_nn : 0 ≤ y - z := sub_nonneg.mpr hz.2
      have hyz_le : y - z ≤ b - a := by linarith [hz.1, hy.2]
      have hsplit : (y - z) * m z * u z - (y - z) * m' z * v z =
          (y - z) * (m z - m' z) * v z + (y - z) * m z * (u z - v z) := by ring
      rw [hsplit]
      have hWz_le : W z ≤ S := hmax hzab
      have huv_le : |u z - v z| ≤ S * Real.exp (K * F z) := by
        have hmul := mul_le_mul_of_nonneg_right hWz_le (Real.exp_pos (K * F z)).le
        have hcancel : Real.exp (-(K * F z)) * |u z - v z| * Real.exp (K * F z) = |u z - v z| := by
          rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        simpa [W, hcancel] using hmul
      have hmz_nn : 0 ≤ m z := hm_nonneg z
      have hterm1 : (y - z) * |m z - m' z| * |v z| ≤ (b - a) * |m z - m' z| * Mv :=
        mul_le_mul (mul_le_mul_of_nonneg_right hyz_le (abs_nonneg _)) (hMv z hzab)
          (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) (abs_nonneg _))
      have hterm2 : (y - z) * m z * |u z - v z| ≤ (b - a) * m z * (S * Real.exp (K * F z)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hyz_le hmz_nn) huv_le
          (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) hmz_nn)
      calc |(y - z) * (m z - m' z) * v z + (y - z) * m z * (u z - v z)|
          ≤ |(y - z) * (m z - m' z) * v z| + |(y - z) * m z * (u z - v z)| := abs_add_le _ _
        _ = (y - z) * |m z - m' z| * |v z| + (y - z) * m z * |u z - v z| := by
              rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hyz_nn, abs_of_nonneg hmz_nn]
        _ ≤ (b - a) * |m z - m' z| * Mv + (b - a) * m z * (S * Real.exp (K * F z)) :=
              add_le_add hterm1 hterm2
        _ = (b - a) * Mv * |m z - m' z| + (b - a) * S * (m z * Real.exp (K * F z)) := by ring
    have hint1 : IntervalIntegrable (fun z => (b - a) * Mv * |m z - m' z|) volume a y :=
      (intervalIntegrable_on_sub (hm_int.sub hm'_int).abs (Set.left_mem_Icc.mpr hab) hy).const_mul _
    have hint2 : IntervalIntegrable (fun z => (b - a) * S * (m z * Real.exp (K * F z))) volume a y := by
      have hcont_exp : ContinuousOn (fun z => Real.exp (K * F z)) (Set.Icc a b) :=
        Real.continuous_exp.comp_continuousOn (hF_cont.const_mul K)
      exact (intervalIntegrable_on_sub (hm_int.mul_continuousOn hcont_exp isCompact_Icc)
        (Set.left_mem_Icc.mpr hab) hy).const_mul _
    have hint_le : |∫ z in a..y, ((y - z) * m z * u z - (y - z) * m' z * v z)| ≤
        (b - a) * Mv * (∫ z in a..b, |m z - m' z|) +
          (b - a) * S * ((Real.exp (K * F y) - 1) / K) := by
      calc |∫ z in a..y, ((y - z) * m z * u z - (y - z) * m' z * v z)|
          ≤ ∫ z in a..y, |(y - z) * m z * u z - (y - z) * m' z * v z| :=
            intervalIntegral.abs_integral_le_integral_abs hy.1
        _ ≤ ∫ z in a..y, ((b - a) * Mv * |m z - m' z| + (b - a) * S * (m z * Real.exp (K * F z))) :=
            intervalIntegral.integral_mono_on hy.1 (hint_u.sub hint_v).abs (hint1.add hint2) hpt_diff
        _ = (b - a) * Mv * (∫ z in a..y, |m z - m' z|) +
              (b - a) * S * (∫ z in a..y, m z * Real.exp (K * F z)) := by
            rw [intervalIntegral.integral_add hint1 hint2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        _ ≤ (b - a) * Mv * (∫ z in a..b, |m z - m' z|) +
              (b - a) * S * ((Real.exp (K * F y) - 1) / K) := by
            rw [integral_mul_exp_antideriv_eq hab hK hm_nonneg hm_int hy]
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_on_sub (hm_int.sub hm'_int).abs (Set.left_mem_Icc.mpr hab) hy)
              (intervalIntegrable_on_sub (hm_int.sub hm'_int).abs hy (Set.right_mem_Icc.mpr hab))
            change (∫ z in a..y, |m z - m' z|) + (∫ z in y..b, |m z - m' z|) =
              ∫ z in a..b, |m z - m' z| at hadd
            have hnn : 0 ≤ ∫ z in y..b, |m z - m' z| :=
              intervalIntegral.integral_nonneg hy.2 fun _ _ => abs_nonneg _
            have hba_nn : 0 ≤ (b - a) * Mv := mul_nonneg (sub_nonneg.mpr hab) hMv_nn
            nlinarith
    have huv_abs : |u y - v y| ≤ E + (2 * (b - a) / K) * S * Real.exp (K * F y) := by
      have h1 : |u y - v y| ≤ |α - α'| + |β - β'| * (y - a) +
          2 * |∫ z in a..y, ((y - z) * m z * u z - (y - z) * m' z * v z)| := by
        rw [hdiff_eq]
        have htri1 := abs_add_le ((α - α') + (β - β') * (y - a))
          (2 * ∫ z in a..y, ((y - z) * m z * u z - (y - z) * m' z * v z))
        have htri2 := abs_add_le (α - α') ((β - β') * (y - a))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri1
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hy.1)] at htri2
        linarith
      have hya_le : |β - β'| * (y - a) ≤ |β - β'| * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith [hy.2]) (abs_nonneg _)
      have hsub1 : (Real.exp (K * F y) - 1) / K ≤ Real.exp (K * F y) / K := by
        gcongr; linarith
      have hbaS_nn : 0 ≤ 2 * (b - a) * S := by
        have := sub_nonneg.mpr hab; positivity
      have h2 : 2 * ((b - a) * S * ((Real.exp (K * F y) - 1) / K)) ≤
          (2 * (b - a) / K) * S * Real.exp (K * F y) := by
        calc 2 * ((b - a) * S * ((Real.exp (K * F y) - 1) / K))
            = (2 * (b - a) * S) * ((Real.exp (K * F y) - 1) / K) := by ring
          _ ≤ (2 * (b - a) * S) * (Real.exp (K * F y) / K) :=
              mul_le_mul_of_nonneg_left hsub1 hbaS_nn
          _ = (2 * (b - a) / K) * S * Real.exp (K * F y) := by ring
      linarith
    have hexp_le1 : Real.exp (-(K * F y)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      nlinarith [hF_nn y hy]
    have hcoeff : 2 * (b - a) / K ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hK (by norm_num : (0 : ℝ) < 2)]
      linarith [sub_nonneg.mpr hab]
    have hE_nn : 0 ≤ E := by
      have hba := sub_nonneg.mpr hab
      have hD_nn : 0 ≤ ∫ z in a..b, |m z - m' z| :=
        intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
      positivity
    calc W y = Real.exp (-(K * F y)) * |u y - v y| := rfl
      _ ≤ Real.exp (-(K * F y)) * (E + (2 * (b - a) / K) * S * Real.exp (K * F y)) :=
          mul_le_mul_of_nonneg_left huv_abs (Real.exp_pos _).le
      _ = Real.exp (-(K * F y)) * E + (2 * (b - a) / K) * S := by
          rw [mul_add]
          congr 1
          calc Real.exp (-(K * F y)) * ((2 * (b - a) / K) * S * Real.exp (K * F y))
              = (2 * (b - a) / K) * S * (Real.exp (-(K * F y)) * Real.exp (K * F y)) := by ring
            _ = (2 * (b - a) / K) * S := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 1 * E + (1 / 2 : ℝ) * S := add_le_add (mul_le_mul_of_nonneg_right hexp_le1 hE_nn)
          (mul_le_mul_of_nonneg_right hcoeff hS_nn)
      _ = E + (1 / 2 : ℝ) * S := by ring
  have hS_le : S ≤ 2 * E := by
    have := hstep y0 hy0
    linarith
  intro y hy
  have hWy_le : W y ≤ 2 * E := le_trans (hmax hy) hS_le
  have hmul := mul_le_mul_of_nonneg_right hWy_le (Real.exp_pos (K * F y)).le
  have hcancel : Real.exp (-(K * F y)) * |u y - v y| * Real.exp (K * F y) = |u y - v y| := by
    rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hFy_le : Real.exp (K * F y) ≤ Real.exp (K * F b) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hF_le y hy) hK.le)
  have hE_nn : 0 ≤ E := by
    have hba := sub_nonneg.mpr hab
    have hD_nn : 0 ≤ ∫ z in a..b, |m z - m' z| :=
      intervalIntegral.integral_nonneg hab fun _ _ => abs_nonneg _
    positivity
  calc |u y - v y|
      ≤ 2 * E * Real.exp (K * F y) := by simpa [W, hcancel] using hmul
    _ ≤ 2 * E * Real.exp (K * F b) := mul_le_mul_of_nonneg_left hFy_le (by positivity)
    _ = 2 * Real.exp (K * F b) * E := by ring
lemma sl_ivp_unique {m u v : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc a b) volume)
    (hu : IsSLIVP m a b α β u) (hv : IsSLIVP m a b α β v) :
    ∀ y ∈ Set.Icc a b, u y = v y := by
  obtain ⟨y0, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hv.1.abs
  have hMv_nn : 0 ≤ |v y0| := abs_nonneg _
  have hdist := sl_ivp_dist_le hab hm_nonneg hm_int hm_int hu hv (fun y hy => hmax hy) hMv_nn
  intro y hy
  have h := hdist y hy
  simp at h
  exact sub_eq_zero.mp h
def picardStep (m : ℝ → ℝ) (a α β : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  α + β * (y - a) + 2 * ∫ z in a..y, (y - z) * m z * f z
def picardSeq (m : ℝ → ℝ) (a α β : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun y => α + β * (y - a)
  | n + 1 => picardStep m a α β (picardSeq m a α β n)
lemma continuousOn_picardStep {m f : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hm_int : IntegrableOn m (Set.Icc a b) volume) (hf : ContinuousOn f (Set.Icc a b)) :
    ContinuousOn (picardStep m a α β f) (Set.Icc a b) := by
  have hmf : IntegrableOn (fun z => m z * f z) (Set.Icc a b) volume :=
    isSLIVP_mul_integrableOn hm_int hf
  have hzm : IntegrableOn (fun z => z * (m z * f z)) (Set.Icc a b) volume :=
    hmf.continuousOn_mul continuousOn_id isCompact_Icc
  have h1 : ContinuousOn (fun y => ∫ z in a..y, m z * f z) (Set.Icc a b) :=
    continuousOn_primitive_Icc hab hmf
  have h2 : ContinuousOn (fun y => ∫ z in a..y, z * (m z * f z)) (Set.Icc a b) :=
    continuousOn_primitive_Icc hab hzm
  have heq : Set.EqOn (picardStep m a α β f)
      (fun y => α + β * (y - a) + 2 * (y * (∫ z in a..y, m z * f z) - ∫ z in a..y, z * (m z * f z)))
      (Set.Icc a b) := by
    intro y hy
    simp only [picardStep]
    congr 2
    have hsplit : (fun z => (y - z) * m z * f z) = fun z => y * (m z * f z) - z * (m z * f z) := by
      funext z; ring
    rw [hsplit, intervalIntegral.integral_sub
      ((intervalIntegrable_on_sub hmf (Set.left_mem_Icc.mpr hab) hy).const_mul y)
      (intervalIntegrable_on_sub hzm (Set.left_mem_Icc.mpr hab) hy),
      intervalIntegral.integral_const_mul]
  exact ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
    (continuousOn_const.mul ((continuousOn_id.mul h1).sub h2))).congr heq
lemma continuousOn_picardSeq {m : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hm_int : IntegrableOn m (Set.Icc a b) volume) :
    ∀ n, ContinuousOn (picardSeq m a α β n) (Set.Icc a b)
  | 0 => continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  | n + 1 => continuousOn_picardStep hab hm_int (continuousOn_picardSeq hab hm_int n)
lemma exists_sl_ivp {m : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc a b) volume) (α β : ℝ) :
    ∃ u : ℝ → ℝ, IsSLIVP m a b α β u := by
  let K : ℝ := 4 * (b - a) + 1
  have hK : 0 < K := by linarith [sub_nonneg.mpr hab]
  let F : ℝ → ℝ := fun z => ∫ t in a..z, m t
  have hF_nn : ∀ z ∈ Set.Icc a b, 0 ≤ F z := fun z hz =>
    intervalIntegral.integral_nonneg hz.1 fun t _ => hm_nonneg t
  have hF_le : ∀ z ∈ Set.Icc a b, F z ≤ F b := by
    intro z hz
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hz)
      (intervalIntegrable_on_sub hm_int hz (Set.right_mem_Icc.mpr hab))
    have hnn : 0 ≤ ∫ t in z..b, m t :=
      intervalIntegral.integral_nonneg hz.2 fun t _ => hm_nonneg t
    linarith [hadd]
  have hF_cont : ContinuousOn F (Set.Icc a b) := continuousOn_primitive_Icc hab hm_int
  let seq := picardSeq m a α β
  have hseq_cont : ∀ n, ContinuousOn (seq n) (Set.Icc a b) := continuousOn_picardSeq hab hm_int
  let C0 : ℝ := 2 * (b - a) * (|α| + |β| * (b - a)) * F b + 1
  have hC0_nn : 0 ≤ C0 := by
    have hba := sub_nonneg.mpr hab
    have hFb := hF_nn b (Set.right_mem_Icc.mpr hab)
    positivity
  have hdiff_bound : ∀ n, ∀ y ∈ Set.Icc a b,
      |seq (n + 1) y - seq n y| ≤ C0 * (1 / 2 : ℝ) ^ n * Real.exp (K * F y) := by
    intro n
    induction n with
    | zero =>
        intro y hy
        simp only [seq, picardSeq, picardStep, pow_zero, mul_one, add_sub_cancel_left]
        have hint0 := isSLIVP_kernel_integrable hm_int (hseq_cont 0) hab hy
        have hpt : ∀ z ∈ Set.Icc a y,
            |(y - z) * m z * (α + β * (z - a))| ≤ (b - a) * (|α| + |β| * (b - a)) * m z := by
          intro z hz
          have hmz_nn : 0 ≤ m z := hm_nonneg z
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2), abs_of_nonneg hmz_nn]
          have h1 : y - z ≤ b - a := by linarith [hz.1, hy.2]
          have h2 : |α + β * (z - a)| ≤ |α| + |β| * (b - a) := by
            calc |α + β * (z - a)|
                ≤ |α| + |β * (z - a)| := abs_add_le _ _
              _ = |α| + |β| * (z - a) := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.1)]
              _ ≤ |α| + |β| * (b - a) := by
                  have : z - a ≤ b - a := by linarith [hz.2, hy.2]
                  gcongr
          have h3 : (y - z) * m z ≤ (b - a) * m z :=
            mul_le_mul_of_nonneg_right h1 hmz_nn
          calc (y - z) * m z * |α + β * (z - a)|
              ≤ (b - a) * m z * (|α| + |β| * (b - a)) :=
                mul_le_mul h3 h2 (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) hmz_nn)
            _ = (b - a) * (|α| + |β| * (b - a)) * m z := by ring
        have hI_le : |2 * ∫ z in a..y, (y - z) * m z * (α + β * (z - a))| ≤ C0 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have h1 : |∫ z in a..y, (y - z) * m z * (α + β * (z - a))| ≤
              (b - a) * (|α| + |β| * (b - a)) * F y := by
            calc |∫ z in a..y, (y - z) * m z * (α + β * (z - a))|
                ≤ ∫ z in a..y, |(y - z) * m z * (α + β * (z - a))| :=
                  intervalIntegral.abs_integral_le_integral_abs hy.1
              _ ≤ ∫ z in a..y, (b - a) * (|α| + |β| * (b - a)) * m z :=
                  intervalIntegral.integral_mono_on hy.1 hint0.abs
                    ((intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hy).const_mul _) hpt
              _ = (b - a) * (|α| + |β| * (b - a)) * F y := intervalIntegral.integral_const_mul _ _
          have hFy := hF_le y hy
          have hba := sub_nonneg.mpr hab
          have hfac : 0 ≤ (b - a) * (|α| + |β| * (b - a)) := by positivity
          have : 2 * ((b - a) * (|α| + |β| * (b - a)) * F y) ≤
              2 * (b - a) * (|α| + |β| * (b - a)) * F b := by nlinarith
          linarith
        have hexp_ge : 1 ≤ Real.exp (K * F y) := Real.one_le_exp (mul_nonneg hK.le (hF_nn y hy))
        nlinarith
    | succ n ih =>
        intro y hy
        have hsub : seq (n + 2) y - seq (n + 1) y =
            2 * ∫ z in a..y, (y - z) * m z * (seq (n + 1) z - seq n z) := by
          change picardStep m a α β (seq (n + 1)) y - picardStep m a α β (seq n) y = _
          simp only [picardStep]
          have h1 := isSLIVP_kernel_integrable hm_int (hseq_cont (n + 1)) hab hy
          have h2 := isSLIVP_kernel_integrable hm_int (hseq_cont n) hab hy
          rw [show (α + β * (y - a) + 2 * ∫ z in a..y, (y - z) * m z * seq (n + 1) z) -
              (α + β * (y - a) + 2 * ∫ z in a..y, (y - z) * m z * seq n z) =
              2 * ((∫ z in a..y, (y - z) * m z * seq (n + 1) z) -
                (∫ z in a..y, (y - z) * m z * seq n z)) by ring,
            ← intervalIntegral.integral_sub h1 h2]
          congr 2; funext z; ring
        rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hhint : IntervalIntegrable (fun z => (y - z) * m z * (seq (n + 1) z - seq n z)) volume a y := by
          have h1 := isSLIVP_kernel_integrable hm_int (hseq_cont (n + 1)) hab hy
          have h2 := isSLIVP_kernel_integrable hm_int (hseq_cont n) hab hy
          exact (h1.sub h2).congr fun z _ => by ring
        have hdom_int : IntervalIntegrable
            (fun z => (b - a) * (C0 * (1 / 2 : ℝ) ^ n) * (m z * Real.exp (K * F z))) volume a y := by
          have hcont_exp : ContinuousOn (fun z => Real.exp (K * F z)) (Set.Icc a b) :=
            Real.continuous_exp.comp_continuousOn (hF_cont.const_mul K)
          exact (intervalIntegrable_on_sub (hm_int.mul_continuousOn hcont_exp isCompact_Icc)
            (Set.left_mem_Icc.mpr hab) hy).const_mul _
        have hpt : ∀ z ∈ Set.Icc a y,
            |(y - z) * m z * (seq (n + 1) z - seq n z)| ≤
              (b - a) * (C0 * (1 / 2 : ℝ) ^ n) * (m z * Real.exp (K * F z)) := by
          intro z hz
          have hzab : z ∈ Set.Icc a b := ⟨hz.1, le_trans hz.2 hy.2⟩
          have hmz_nn : 0 ≤ m z := hm_nonneg z
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2), abs_of_nonneg hmz_nn]
          have h1 : y - z ≤ b - a := by linarith [hz.1, hy.2]
          have h2 := ih z hzab
          calc (y - z) * m z * |seq (n + 1) z - seq n z|
              ≤ (b - a) * m z * (C0 * (1 / 2 : ℝ) ^ n * Real.exp (K * F z)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 hmz_nn) h2
                  (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) hmz_nn)
            _ = (b - a) * (C0 * (1 / 2 : ℝ) ^ n) * (m z * Real.exp (K * F z)) := by ring
        have hcoeff : 2 * (b - a) / K ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hK (by norm_num : (0 : ℝ) < 2)]
          linarith [sub_nonneg.mpr hab]
        calc 2 * |∫ z in a..y, (y - z) * m z * (seq (n + 1) z - seq n z)|
            ≤ 2 * ∫ z in a..y, |(y - z) * m z * (seq (n + 1) z - seq n z)| := by
              gcongr; exact intervalIntegral.abs_integral_le_integral_abs hy.1
          _ ≤ 2 * ∫ z in a..y, (b - a) * (C0 * (1 / 2 : ℝ) ^ n) * (m z * Real.exp (K * F z)) := by
              gcongr; exact intervalIntegral.integral_mono_on hy.1 hhint.abs hdom_int hpt
          _ = 2 * ((b - a) * (C0 * (1 / 2 : ℝ) ^ n) * ((Real.exp (K * F y) - 1) / K)) := by
              rw [intervalIntegral.integral_const_mul,
                integral_mul_exp_antideriv_eq hab hK hm_nonneg hm_int hy]
          _ ≤ 2 * ((b - a) * (C0 * (1 / 2 : ℝ) ^ n) * (Real.exp (K * F y) / K)) := by
              have hba := sub_nonneg.mpr hab
              have hfac : 0 ≤ (b - a) * (C0 * (1 / 2 : ℝ) ^ n) := by positivity
              gcongr; linarith
          _ = (2 * (b - a) / K) * (C0 * (1 / 2 : ℝ) ^ n * Real.exp (K * F y)) := by ring
          _ ≤ (1 / 2 : ℝ) * (C0 * (1 / 2 : ℝ) ^ n * Real.exp (K * F y)) := by
              have : 0 ≤ C0 * (1 / 2 : ℝ) ^ n * Real.exp (K * F y) := by positivity
              exact mul_le_mul_of_nonneg_right hcoeff this
          _ = C0 * (1 / 2 : ℝ) ^ (n + 1) * Real.exp (K * F y) := by rw [pow_succ]; ring
  let M : ℝ := C0 * Real.exp (K * F b)
  have hM_nn : 0 ≤ M := by positivity
  have hdiff_unif : ∀ n, ∀ y ∈ Set.Icc a b, |seq (n + 1) y - seq n y| ≤ M * (1 / 2 : ℝ) ^ n := by
    intro n y hy
    have h1 := hdiff_bound n y hy
    have h2 : Real.exp (K * F y) ≤ Real.exp (K * F b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hF_le y hy) hK.le)
    calc |seq (n + 1) y - seq n y|
        ≤ C0 * (1 / 2 : ℝ) ^ n * Real.exp (K * F y) := h1
      _ ≤ C0 * (1 / 2 : ℝ) ^ n * Real.exp (K * F b) := by gcongr
      _ = M * (1 / 2 : ℝ) ^ n := by ring
  let u : ℝ → ℝ := fun y => seq 0 y + ∑' n : ℕ, (seq (n + 1) y - seq n y)
  have hsumm_half : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htend_half : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsumm : ∀ y ∈ Set.Icc a b, Summable (fun n => seq (n + 1) y - seq n y) := by
    intro y hy
    refine Summable.of_norm_bounded (g := fun n => M * (1 / 2 : ℝ) ^ n)
      (hsumm_half.mul_left M) fun n => ?_
    simpa [Real.norm_eq_abs] using hdiff_unif n y hy
  have htend_unif : ∀ n, ∀ y ∈ Set.Icc a b, |seq n y - u y| ≤ 2 * M * (1 / 2 : ℝ) ^ n := by
    intro n y hy
    have htel : seq n y - seq 0 y = ∑ k ∈ Finset.range n, (seq (k + 1) y - seq k y) := by
      induction n with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hsplit := (hsumm y hy).sum_add_tsum_nat_add n
    have hsum_eq : u y - seq n y = ∑' k : ℕ, (seq (n + k + 1) y - seq (n + k) y) := by
      dsimp only [u]
      have : (∑ k ∈ Finset.range n, (seq (k + 1) y - seq k y)) +
          (∑' k : ℕ, (seq (k + n + 1) y - seq (k + n) y)) =
          ∑' k : ℕ, (seq (k + 1) y - seq k y) := hsplit
      have hcomm : (∑' k : ℕ, (seq (k + n + 1) y - seq (k + n) y)) =
          ∑' k : ℕ, (seq (n + k + 1) y - seq (n + k) y) := by
        congr 1; funext k; rw [add_comm k n]
      rw [hcomm] at this
      linarith [htel, this]
    rw [abs_sub_comm, hsum_eq]
    have htail_summ : Summable (fun k : ℕ => M * (1 / 2 : ℝ) ^ (n + k)) := by
      have : (fun k : ℕ => M * (1 / 2 : ℝ) ^ (n + k)) = fun k => (M * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ k := by
        funext k; rw [pow_add]; ring
      rw [this]
      exact hsumm_half.mul_left _
    have h1 : |∑' k : ℕ, (seq (n + k + 1) y - seq (n + k) y)| ≤
        ∑' k : ℕ, |seq (n + k + 1) y - seq (n + k) y| := by
      simpa [Real.norm_eq_abs] using
        norm_tsum_le_tsum_norm ((hsumm y hy).comp_injective (add_right_injective n)).norm
    have h2 : (∑' k : ℕ, |seq (n + k + 1) y - seq (n + k) y|) ≤ ∑' k : ℕ, M * (1 / 2 : ℝ) ^ (n + k) :=
      (((hsumm y hy).comp_injective (add_right_injective n)).norm).tsum_le_tsum
        (fun k => hdiff_unif (n + k) y hy) htail_summ
    have h3 : (∑' k : ℕ, M * (1 / 2 : ℝ) ^ (n + k)) = 2 * M * (1 / 2 : ℝ) ^ n := by
      have : (fun k : ℕ => M * (1 / 2 : ℝ) ^ (n + k)) = fun k => (M * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ k := by
        funext k; rw [pow_add]; ring
      rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    exact le_trans (le_trans h1 h2) h3.le
  have hu_cont : ContinuousOn u (Set.Icc a b) := by
    have hunif : TendstoUniformlyOn seq u atTop (Set.Icc a b) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have ht : Tendsto (fun n : ℕ => 2 * M * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using htend_half.const_mul (2 * M)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) ε hε
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn y hy => ?_⟩
      have h1 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt (htend_unif n y hy) h1
    exact hunif.continuousOn (Filter.Eventually.of_forall hseq_cont).frequently
  refine ⟨u, hu_cont, fun y hy => ?_⟩
  have hLHS : Tendsto (fun n => seq (n + 1) y) atTop (𝓝 (u y)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by simpa [Real.norm_eq_abs] using htend_unif (n + 1) y hy) ?_
    simpa using (htend_half.comp (tendsto_add_atTop_nat 1)).const_mul (2 * M)
  have hRHS : Tendsto (fun n => picardStep m a α β (seq n) y) atTop
      (𝓝 (α + β * (y - a) + 2 * ∫ z in a..y, (y - z) * m z * u z)) := by
    have hint_diff : Tendsto (fun n => ∫ z in a..y, (y - z) * m z * seq n z) atTop
        (𝓝 (∫ z in a..y, (y - z) * m z * u z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun n : ℕ => (b - a) * (2 * M) * F b * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using htend_half.const_mul ((b - a) * (2 * M) * F b)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
      rw [Real.norm_eq_abs, ← intervalIntegral.integral_sub
        (isSLIVP_kernel_integrable hm_int (hseq_cont n) hab hy)
        (isSLIVP_kernel_integrable hm_int hu_cont hab hy)]
      have hpt : ∀ z ∈ Set.Icc a y,
          |(y - z) * m z * seq n z - (y - z) * m z * u z| ≤
            (b - a) * (2 * M * (1 / 2 : ℝ) ^ n) * m z := by
        intro z hz
        have hzab : z ∈ Set.Icc a b := ⟨hz.1, le_trans hz.2 hy.2⟩
        have hmz_nn : 0 ≤ m z := hm_nonneg z
        rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2),
          abs_of_nonneg hmz_nn]
        have h1 : y - z ≤ b - a := by linarith [hz.1, hy.2]
        have h2 := htend_unif n z hzab
        calc (y - z) * m z * |seq n z - u z|
            ≤ (b - a) * m z * (2 * M * (1 / 2 : ℝ) ^ n) :=
              mul_le_mul (mul_le_mul_of_nonneg_right h1 hmz_nn) h2
                (abs_nonneg _) (mul_nonneg (sub_nonneg.mpr hab) hmz_nn)
          _ = (b - a) * (2 * M * (1 / 2 : ℝ) ^ n) * m z := by ring
      calc |∫ z in a..y, ((y - z) * m z * seq n z - (y - z) * m z * u z)|
          ≤ ∫ z in a..y, |(y - z) * m z * seq n z - (y - z) * m z * u z| :=
            intervalIntegral.abs_integral_le_integral_abs hy.1
        _ ≤ ∫ z in a..y, (b - a) * (2 * M * (1 / 2 : ℝ) ^ n) * m z :=
            intervalIntegral.integral_mono_on hy.1
              ((isSLIVP_kernel_integrable hm_int (hseq_cont n) hab hy).sub
                (isSLIVP_kernel_integrable hm_int hu_cont hab hy)).abs
              ((intervalIntegrable_on_sub hm_int (Set.left_mem_Icc.mpr hab) hy).const_mul _) hpt
        _ = (b - a) * (2 * M * (1 / 2 : ℝ) ^ n) * F y := intervalIntegral.integral_const_mul _ _
        _ ≤ (b - a) * (2 * M * (1 / 2 : ℝ) ^ n) * F b := by
            have hba := sub_nonneg.mpr hab
            have : 0 ≤ (b - a) * (2 * M * (1 / 2 : ℝ) ^ n) := by positivity
            exact mul_le_mul_of_nonneg_left (hF_le y hy) this
        _ = (b - a) * (2 * M) * F b * (1 / 2 : ℝ) ^ n := by ring
    exact tendsto_const_nhds.add (hint_diff.const_mul 2)
  exact tendsto_nhds_unique hLHS hRHS
lemma sl_ivp_nonneg_ge {m u : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc a b) volume)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hu : IsSLIVP m a b α β u) :
    ∀ y ∈ Set.Icc a b, α + β * (y - a) ≤ u y := by
  have hneg_cont : ContinuousOn (fun z => max (-u z) 0) (Set.Icc a b) :=
    (continuous_id.max continuous_const).comp_continuousOn hu.1.neg
  have hmin_zero : ∀ z ∈ Set.Icc a b, 0 ≤ u z := by
    let K : ℝ := 4 * (b - a) + 1
    have hK : 0 < K := by linarith [sub_nonneg.mpr hab]
    let F : ℝ → ℝ := fun z => ∫ t in a..z, m t
    have hF_cont : ContinuousOn F (Set.Icc a b) := continuousOn_primitive_Icc hab hm_int
    let W : ℝ → ℝ := fun z => Real.exp (-(K * F z)) * max (-u z) 0
    have hW_cont : ContinuousOn W (Set.Icc a b) :=
      (Real.continuous_exp.comp_continuousOn (hF_cont.const_mul K).neg).mul hneg_cont
    obtain ⟨y0, hy0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hW_cont
    let S : ℝ := W y0
    have hS_nn : 0 ≤ S := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    have hS_le : S ≤ (1 / 2 : ℝ) * S := by
      by_cases hu0 : 0 ≤ u y0
      · have hW0 : S = 0 := by
          simp only [S, W, max_eq_right (by linarith : -u y0 ≤ 0), mul_zero]
        linarith
      · push Not at hu0
        have hW0 : S = Real.exp (-(K * F y0)) * (-u y0) := by
          simp only [S, W, max_eq_left (by linarith : 0 ≤ -u y0)]
        have huy0 := hu.2 y0 hy0
        have hneg_le : -u y0 ≤ 2 * ∫ z in a..y0, (y0 - z) * m z * max (-u z) 0 := by
          have hint1 := isSLIVP_kernel_integrable hm_int hu.1 hab hy0
          have hint2 := isSLIVP_kernel_integrable hm_int hneg_cont hab hy0
          have hlin_nn : 0 ≤ α + β * (y0 - a) := by nlinarith [hy0.1]
          have hmono : (∫ z in a..y0, -((y0 - z) * m z * u z)) ≤
              ∫ z in a..y0, (y0 - z) * m z * max (-u z) 0 := by
            refine intervalIntegral.integral_mono_on hy0.1 hint1.neg hint2 fun z hz => ?_
            have h1 : -((y0 - z) * m z * u z) = (y0 - z) * m z * (-u z) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left (le_max_left _ _)
              (mul_nonneg (sub_nonneg.mpr hz.2) (hm_nonneg z))
          rw [intervalIntegral.integral_neg] at hmono
          linarith
        have hpt : ∀ z ∈ Set.Icc a y0,
            (y0 - z) * m z * max (-u z) 0 ≤ (b - a) * S * (m z * Real.exp (K * F z)) := by
          intro z hz
          have hzab : z ∈ Set.Icc a b := ⟨hz.1, le_trans hz.2 hy0.2⟩
          have hmz_nn : 0 ≤ m z := hm_nonneg z
          have hWz : max (-u z) 0 ≤ S * Real.exp (K * F z) := by
            have hmul := mul_le_mul_of_nonneg_right (hmax hzab) (Real.exp_pos (K * F z)).le
            have hcancel : Real.exp (-(K * F z)) * max (-u z) 0 * Real.exp (K * F z) = max (-u z) 0 := by
              rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            simpa [W, hcancel] using hmul
          have h1 : y0 - z ≤ b - a := by linarith [hz.1, hy0.2]
          calc (y0 - z) * m z * max (-u z) 0
              ≤ (b - a) * m z * (S * Real.exp (K * F z)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1 hmz_nn) hWz
                  (le_max_right _ _) (mul_nonneg (sub_nonneg.mpr hab) hmz_nn)
            _ = (b - a) * S * (m z * Real.exp (K * F z)) := by ring
        have hint_dom : IntervalIntegrable
            (fun z => (b - a) * S * (m z * Real.exp (K * F z))) volume a y0 := by
          have hcont_exp : ContinuousOn (fun z => Real.exp (K * F z)) (Set.Icc a b) :=
            Real.continuous_exp.comp_continuousOn (hF_cont.const_mul K)
          exact (intervalIntegrable_on_sub (hm_int.mul_continuousOn hcont_exp isCompact_Icc)
            (Set.left_mem_Icc.mpr hab) hy0).const_mul _
        have hI_le : -u y0 ≤ (2 * (b - a) / K) * S * Real.exp (K * F y0) := by
          calc -u y0
              ≤ 2 * ∫ z in a..y0, (y0 - z) * m z * max (-u z) 0 := hneg_le
            _ ≤ 2 * ∫ z in a..y0, (b - a) * S * (m z * Real.exp (K * F z)) := by
                gcongr
                exact intervalIntegral.integral_mono_on hy0.1
                  (isSLIVP_kernel_integrable hm_int hneg_cont hab hy0) hint_dom hpt
            _ = 2 * ((b - a) * S * ((Real.exp (K * F y0) - 1) / K)) := by
                rw [intervalIntegral.integral_const_mul,
                  integral_mul_exp_antideriv_eq hab hK hm_nonneg hm_int hy0]
            _ ≤ 2 * ((b - a) * S * (Real.exp (K * F y0) / K)) := by
                have : 0 ≤ (b - a) * S := mul_nonneg (sub_nonneg.mpr hab) hS_nn
                gcongr; linarith
            _ = (2 * (b - a) / K) * S * Real.exp (K * F y0) := by ring
        have hcoeff : 2 * (b - a) / K ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hK (by norm_num : (0 : ℝ) < 2)]
          linarith [sub_nonneg.mpr hab]
        calc S = Real.exp (-(K * F y0)) * (-u y0) := hW0
          _ ≤ Real.exp (-(K * F y0)) * ((2 * (b - a) / K) * S * Real.exp (K * F y0)) :=
              mul_le_mul_of_nonneg_left hI_le (Real.exp_pos _).le
          _ = (2 * (b - a) / K) * S := by
              calc Real.exp (-(K * F y0)) * ((2 * (b - a) / K) * S * Real.exp (K * F y0))
                  = (2 * (b - a) / K) * S * (Real.exp (-(K * F y0)) * Real.exp (K * F y0)) := by ring
                _ = (2 * (b - a) / K) * S := by
                    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ (1 / 2 : ℝ) * S := mul_le_mul_of_nonneg_right hcoeff hS_nn
    have hS_zero : S = 0 := by linarith
    intro z hz
    have hWz : W z ≤ 0 := hS_zero ▸ hmax hz
    have hmax_le : max (-u z) 0 ≤ 0 :=
      nonpos_of_mul_nonpos_right hWz (Real.exp_pos _)
    linarith [le_max_left (-u z) 0]
  intro y hy
  rw [hu.2 y hy]
  have hnn : 0 ≤ ∫ z in a..y, (y - z) * m z * u z :=
    intervalIntegral.integral_nonneg hy.1 fun z hz =>
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (hm_nonneg z))
        (hmin_zero z ⟨hz.1, le_trans hz.2 hy.2⟩)
  linarith
lemma sl_ivp_add {m u v : ℝ → ℝ} {a b α₁ β₁ α₂ β₂ : ℝ} (hab : a ≤ b)
    (hm_int : IntegrableOn m (Set.Icc a b) volume)
    (hu : IsSLIVP m a b α₁ β₁ u) (hv : IsSLIVP m a b α₂ β₂ v) :
    IsSLIVP m a b (α₁ + α₂) (β₁ + β₂) (fun y => u y + v y) := by
  refine ⟨hu.1.add hv.1, fun y hy => ?_⟩
  have h1 := hu.2 y hy
  have h2 := hv.2 y hy
  have hint_u := isSLIVP_kernel_integrable hm_int hu.1 hab hy
  have hint_v := isSLIVP_kernel_integrable hm_int hv.1 hab hy
  have heq : (fun z => (y - z) * m z * (u z + v z)) =
      fun z => (y - z) * m z * u z + (y - z) * m z * v z := by funext z; ring
  rw [heq, intervalIntegral.integral_add hint_u hint_v]
  linarith
lemma sl_ivp_smul {m u : ℝ → ℝ} {a b α β : ℝ} (c : ℝ)
    (hu : IsSLIVP m a b α β u) :
    IsSLIVP m a b (c * α) (c * β) (fun y => c * u y) := by
  refine ⟨continuousOn_const.mul hu.1, fun y hy => ?_⟩
  have h1 := hu.2 y hy
  have heq : (fun z => (y - z) * m z * (c * u z)) = fun z => c * ((y - z) * m z * u z) := by
    funext z; ring
  dsimp only
  rw [heq, intervalIntegral.integral_const_mul, h1]
  ring
lemma sl_ivp_shift {m u : ℝ → ℝ} {a b c α β : ℝ} (hab : a ≤ b) (hc : c ∈ Set.Icc a b)
    (hm_int : IntegrableOn m (Set.Icc a b) volume) (hu : IsSLIVP m a b α β u) :
    IsSLIVP m c b (u c) (β + 2 * ∫ z in a..c, m z * u z) u := by
  refine ⟨hu.1.mono (Set.Icc_subset_Icc_left hc.1), fun y hy => ?_⟩
  have hyab : y ∈ Set.Icc a b := ⟨le_trans hc.1 hy.1, hy.2⟩
  have huc := hu.2 c hc
  have huy := hu.2 y hyab
  have hmu_int := isSLIVP_mul_integrableOn hm_int hu.1
  have hi := isSLIVP_kernel_integrableOn (y := y) hm_int hu.1
  have hint_ac : IntervalIntegrable (fun z => (y - z) * m z * u z) volume a c :=
    intervalIntegrable_on_sub hi (Set.left_mem_Icc.mpr hab) hc
  have hint_cy : IntervalIntegrable (fun z => (y - z) * m z * u z) volume c y :=
    intervalIntegrable_on_sub hi hc hyab
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cy
  have hcomb : (∫ z in a..c, (c - z) * m z * u z) + (y - c) * (∫ z in a..c, m z * u z) =
      ∫ z in a..c, (y - z) * m z * u z := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (isSLIVP_kernel_integrable hm_int hu.1 hab hc)
      ((intervalIntegrable_on_sub hmu_int (Set.left_mem_Icc.mpr hab) hc).const_mul (y - c))]
    congr 1; funext z; ring
  linarith
lemma sl_ivp_reflect {m u : ℝ → ℝ} {a b α β : ℝ} (hab : a ≤ b)
    (hm_int : IntegrableOn m (Set.Icc a b) volume) (hu : IsSLIVP m a b α β u) :
    IsSLIVP (fun z => m (a + b - z)) a b (u b) (-(β + 2 * ∫ z in a..b, m z * u z))
      (fun y => u (a + b - y)) := by
  have hmap : Set.MapsTo (fun y => a + b - y) (Set.Icc a b) (Set.Icc a b) := fun y hy =>
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  refine ⟨hu.1.comp (continuous_const.sub continuous_id).continuousOn hmap, fun y hy => ?_⟩
  let x := a + b - y
  have hx : x ∈ Set.Icc a b := hmap hy
  have hux := hu.2 x hx
  have hub := hu.2 b (Set.right_mem_Icc.mpr hab)
  have hmu_int := isSLIVP_mul_integrableOn hm_int hu.1
  have hcomp : (∫ z in a..y, (y - z) * m (a + b - z) * u (a + b - z)) =
      ∫ w in x..b, (w - x) * m w * u w := by
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun w => (w - x) * m w * u w) (a + b) (a := a) (b := y)
    have hsub1 : a + b - y = x := rfl
    have hsub2 : a + b - a = b := by ring
    have hfun : (fun z => (a + b - z - x) * m (a + b - z) * u (a + b - z)) =
        fun z => (y - z) * m (a + b - z) * u (a + b - z) := by
      funext z; dsimp only [x]; ring
    rw [hsub1, hsub2, hfun] at h1
    exact h1
  rw [hcomp]
  have hi := isSLIVP_kernel_integrableOn (y := b) hm_int hu.1
  have hint_ax : IntervalIntegrable (fun w => (b - w) * m w * u w) volume a x :=
    intervalIntegrable_on_sub hi (Set.left_mem_Icc.mpr hab) hx
  have hint_xb : IntervalIntegrable (fun w => (b - w) * m w * u w) volume x b :=
    intervalIntegrable_on_sub hi hx (Set.right_mem_Icc.mpr hab)
  have hsplit_b := intervalIntegral.integral_add_adjacent_intervals hint_ax hint_xb
  have hsplit_m := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_on_sub hmu_int (Set.left_mem_Icc.mpr hab) hx)
    (intervalIntegrable_on_sub hmu_int hx (Set.right_mem_Icc.mpr hab))
  have hcomb1 : (∫ w in a..x, (b - w) * m w * u w) - (b - x) * (∫ w in a..x, m w * u w) =
      ∫ w in a..x, (x - w) * m w * u w := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_ax
      ((intervalIntegrable_on_sub hmu_int (Set.left_mem_Icc.mpr hab) hx).const_mul (b - x))]
    congr 1; funext w; ring
  have hcomb2 : (∫ w in x..b, (b - w) * m w * u w) - (b - x) * (∫ w in x..b, m w * u w) =
      -(∫ w in x..b, (w - x) * m w * u w) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint_xb
      ((intervalIntegrable_on_sub hmu_int hx (Set.right_mem_Icc.mpr hab)).const_mul (b - x)),
      ← intervalIntegral.integral_neg]
    congr 1; funext w; ring
  have hya : y - a = b - x := by dsimp only [x]; ring
  have hba : b - a = (x - a) + (b - x) := by ring
  change u x = u b + -(β + 2 * ∫ z in a..b, m z * u z) * (y - a) + 2 * ∫ w in x..b, (w - x) * m w * u w
  rw [hya, ← hsplit_m]
  have hmul : (b - x) * ((∫ w in a..x, m w * u w) + ∫ w in x..b, m w * u w) =
      (b - x) * (∫ w in a..x, m w * u w) + (b - x) * (∫ w in x..b, m w * u w) := mul_add _ _ _
  have hlin_int : (∫ w in a..b, (b - w) * m w * u w) - (∫ w in a..x, (x - w) * m w * u w) =
      (b - x) * ((∫ w in a..x, m w * u w) + ∫ w in x..b, m w * u w) -
        (∫ w in x..b, (w - x) * m w * u w) := by
    linarith [hsplit_b, hcomb1, hcomb2, hmul]
  have hmul_b : β * (b - a) = β * (x - a) + β * (b - x) := by rw [hba, mul_add]
  linarith [hux, hub, hlin_int, hmul_b]
lemma exists_pPlus {m : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc a b) volume) :
    ∃ p : ℝ → ℝ, IsSLSolOn m a b p ∧ p a = 0 ∧ p b = 1 ∧
      ∀ y ∈ Set.Icc a b, 0 ≤ p y ∧ p y ≤ 1 := by
  obtain ⟨u1, hu1⟩ := exists_sl_ivp hab.le hm_nonneg hm_int 0 1
  have hu1_ge := sl_ivp_nonneg_ge hab.le hm_nonneg hm_int le_rfl zero_le_one hu1
  have hu1_b_pos : 0 < u1 b := by
    have := hu1_ge b (Set.right_mem_Icc.mpr hab.le)
    nlinarith [hab]
  let p : ℝ → ℝ := fun y => (u1 b)⁻¹ * u1 y
  have hp_ivp : IsSLIVP m a b 0 (u1 b)⁻¹ p := by
    simpa using sl_ivp_smul (u1 b)⁻¹ hu1
  refine ⟨p, ⟨0, (u1 b)⁻¹, hp_ivp⟩, ?_, ?_, fun y hy => ?_⟩
  · rw [isSLIVP_at_left hab.le hp_ivp]
  · simp [p, hu1_b_pos.ne']
  · have hnn : 0 ≤ p y := by
      have := sl_ivp_nonneg_ge hab.le hm_nonneg hm_int le_rfl (inv_nonneg.mpr hu1_b_pos.le) hp_ivp y hy
      nlinarith [hy.1, inv_nonneg.mpr hu1_b_pos.le]
    have hle1 : p y ≤ 1 := by
      have hpb := isSLIVP_eq_integral_deriv hab.le hm_int hp_ivp (Set.right_mem_Icc.mpr hab.le)
      have hpy := isSLIVP_eq_integral_deriv hab.le hm_int hp_ivp hy
      have hpm_int := isSLIVP_mul_integrableOn hm_int hp_ivp.1
      have hG_cont : ContinuousOn (fun t => (u1 b)⁻¹ + 2 * ∫ z in a..t, m z * p z) (Set.Icc a b) :=
        continuousOn_const.add (continuousOn_const.mul (continuousOn_primitive_Icc hab.le hpm_int))
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hG_cont.mono (Set.Icc_subset_Icc le_rfl hy.2)).intervalIntegrable_of_Icc (μ := volume) hy.1)
        ((hG_cont.mono (Set.Icc_subset_Icc hy.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) hy.2)
      have hnn_yb : 0 ≤ ∫ t in y..b, ((u1 b)⁻¹ + 2 * ∫ z in a..t, m z * p z) := by
        refine intervalIntegral.integral_nonneg hy.2 fun t ht => ?_
        have htab : t ∈ Set.Icc a b := ⟨le_trans hy.1 ht.1, ht.2⟩
        have h2 : 0 ≤ ∫ z in a..t, m z * p z := by
          refine intervalIntegral.integral_nonneg htab.1 fun z hz => ?_
          have hzab : z ∈ Set.Icc a b := ⟨hz.1, le_trans hz.2 htab.2⟩
          have hpz : 0 ≤ p z := by
            have := sl_ivp_nonneg_ge hab.le hm_nonneg hm_int le_rfl
              (inv_nonneg.mpr hu1_b_pos.le) hp_ivp z hzab
            nlinarith [hz.1, inv_nonneg.mpr hu1_b_pos.le]
          exact mul_nonneg (hm_nonneg z) hpz
        have : 0 ≤ (u1 b)⁻¹ := inv_nonneg.mpr hu1_b_pos.le
        linarith
      have hpb_eq : p b = 1 := by simp [p, hu1_b_pos.ne']
      linarith
    exact ⟨hnn, hle1⟩
lemma integrableOn_Icc_comp_sub_left {m : ℝ → ℝ} {a b : ℝ}
    (hm_int : IntegrableOn m (Set.Icc a b) volume) :
    IntegrableOn (fun z => m (a + b - z)) (Set.Icc a b) volume := by
  have hind : Integrable (Set.indicator (Set.Icc a b) m) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hm_int
  have hcomp : Integrable (fun z => Set.indicator (Set.Icc a b) m (a + b - z)) volume :=
    hind.comp_sub_left (a + b)
  have heq : (fun z => Set.indicator (Set.Icc a b) m (a + b - z)) =
      Set.indicator (Set.Icc a b) (fun z => m (a + b - z)) := by
    funext z
    by_cases hz : z ∈ Set.Icc a b
    · have hz' : a + b - z ∈ Set.Icc a b := ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simp [hz, hz']
    · have hz' : a + b - z ∉ Set.Icc a b := by
        intro h; exact hz ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hz, hz']
  rw [heq] at hcomp
  exact (integrable_indicator_iff measurableSet_Icc).mp hcomp
lemma exists_pMinus {m : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc a b) volume) :
    ∃ p : ℝ → ℝ, IsSLSolOn m a b p ∧ p a = 1 ∧ p b = 0 ∧
      ∀ y ∈ Set.Icc a b, 0 ≤ p y ∧ p y ≤ 1 := by
  let mRev : ℝ → ℝ := fun z => m (a + b - z)
  have hmRev_nn : ∀ y, 0 ≤ mRev y := fun y => hm_nonneg _
  have hmRev_int : IntegrableOn mRev (Set.Icc a b) volume :=
    integrableOn_Icc_comp_sub_left hm_int
  obtain ⟨q, ⟨αq, βq, hq_ivp⟩, hqa, hqb, hq_bounds⟩ := exists_pPlus hab hmRev_nn hmRev_int
  let p : ℝ → ℝ := fun y => q (a + b - y)
  have hp_ivp : IsSLIVP m a b (q b) (-(βq + 2 * ∫ z in a..b, mRev z * q z)) p := by
    have href := sl_ivp_reflect hab.le hmRev_int hq_ivp
    have hm_back : (fun z => mRev (a + b - z)) = m := by funext z; dsimp only [mRev]; congr 1; ring
    rwa [hm_back] at href
  refine ⟨p, ⟨_, _, hp_ivp⟩, ?_, ?_, fun y hy => ?_⟩
  · simp [p, hqb]
  · simp [p, hqa]
  · exact hq_bounds (a + b - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
lemma sl_wSym_decay {m w : ℝ → ℝ} {x R : ℝ} (hR : |x| + 1 < R)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc (-R) R) volume)
    (hw : IsSLSolOn m (-R) R w) (hwL : w (-R) = 1) (hwR : w R = 1)
    (hw_nn : ∀ y ∈ Set.Icc (-R) R, 0 ≤ w y) :
    w x * (2 * (R - |x| - 1) * min (∫ z in x..(x + 1), m z) (∫ z in (x - 1)..x, m z)) ≤ 1 := by
  have hab : -R ≤ R := by linarith [abs_nonneg x]
  have hx_mem : x ∈ Set.Icc (-R) R := ⟨by linarith [(abs_le.mp (by linarith : |x| ≤ R)).1],
    by linarith [(abs_le.mp (by linarith : |x| ≤ R)).2]⟩
  have hxp1 : x + 1 ∈ Set.Icc (-R) R :=
    ⟨by linarith [hx_mem.1], by linarith [(abs_le.mp (by linarith : |x| ≤ R - 1)).2]⟩
  have hxm1 : x - 1 ∈ Set.Icc (-R) R :=
    ⟨by linarith [(abs_le.mp (by linarith : |x| ≤ R - 1)).1], by linarith [hx_mem.2]⟩
  obtain ⟨α, β, hw_ivp⟩ := hw
  let w' : ℝ := β + 2 * ∫ z in (-R)..x, m z * w z
  by_cases hw'_nn : 0 ≤ w'
  · have hshift := sl_ivp_shift hab hx_mem hm_int hw_ivp
    have hm_xR := hm_int.mono_set (Set.Icc_subset_Icc_left hx_mem.1)
    have hge := sl_ivp_nonneg_ge hx_mem.2 hm_nonneg hm_xR (hw_nn x hx_mem) hw'_nn hshift
    have h1 := hshift.2 R (Set.right_mem_Icc.mpr hx_mem.2)
    rw [hwR] at h1
    have hwx_nn : 0 ≤ w x := hw_nn x hx_mem
    have hi := isSLIVP_kernel_integrableOn (y := R) hm_xR hshift.1
    have hint_sub : (∫ z in x..(x + 1), (R - z) * m z * w z) ≤ ∫ z in x..R, (R - z) * m z * w z := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_on_sub hi (Set.left_mem_Icc.mpr hx_mem.2) ⟨by linarith, hxp1.2⟩)
        (intervalIntegrable_on_sub hi ⟨by linarith, hxp1.2⟩ (Set.right_mem_Icc.mpr hx_mem.2))
      have hnn : 0 ≤ ∫ z in (x + 1)..R, (R - z) * m z * w z :=
        intervalIntegral.integral_nonneg hxp1.2 fun z hz =>
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (hm_nonneg z))
            (hw_nn z ⟨by linarith [hz.1, hx_mem.1], hz.2⟩)
      linarith
    have hint_lb : (R - |x| - 1) * w x * (∫ z in x..(x + 1), m z) ≤
        ∫ z in x..(x + 1), (R - z) * m z * w z := by
      have hhm := intervalIntegrable_on_sub hm_int hx_mem hxp1
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (hhm.const_mul _)
        (intervalIntegrable_on_sub hi (Set.left_mem_Icc.mpr hx_mem.2) ⟨by linarith, hxp1.2⟩) fun z hz => ?_
      have hwz_ge : w x ≤ w z := by
        have := hge z ⟨hz.1, le_trans hz.2 hxp1.2⟩
        nlinarith [hz.1]
      have hRz : R - |x| - 1 ≤ R - z := by
        have : x ≤ |x| := le_abs_self x
        linarith [hz.2]
      have hRz_nn : 0 ≤ R - |x| - 1 := by linarith
      have hmz_nn : 0 ≤ m z := hm_nonneg z
      calc (R - |x| - 1) * w x * m z
          = (R - |x| - 1) * m z * w x := by ring
        _ ≤ (R - z) * m z * w z :=
            mul_le_mul (mul_le_mul_of_nonneg_right hRz hmz_nn) hwz_ge hwx_nn
              (mul_nonneg (by linarith [hz.2, hxp1.2]) hmz_nn)
    have hmin_le : min (∫ z in x..(x + 1), m z) (∫ z in (x - 1)..x, m z) ≤ ∫ z in x..(x + 1), m z :=
      min_le_left _ _
    have hfac_nn : 0 ≤ w x * (2 * (R - |x| - 1)) := by
      have : 0 ≤ R - |x| - 1 := by linarith
      positivity
    have hlin : 0 ≤ w x + w' * (R - x) := by nlinarith [hx_mem.2]
    nlinarith
  · push Not at hw'_nn
    let mRev : ℝ → ℝ := fun z => m (-z)
    let wRev : ℝ → ℝ := fun z => w (-z)
    have hsum_zero : (-R) + R = 0 := by ring
    have hwRev_ivp : IsSLIVP mRev (-R) R (w R) (-(β + 2 * ∫ z in (-R)..R, m z * w z)) wRev := by
      have href := sl_ivp_reflect hab hm_int hw_ivp
      simpa [mRev, wRev, hsum_zero] using href
    have hmRev_int : IntegrableOn mRev (Set.Icc (-R) R) volume := by
      simpa [mRev, hsum_zero] using integrableOn_Icc_comp_sub_left hm_int
    have hnegx : -x ∈ Set.Icc (-R) R := ⟨by linarith [hx_mem.2], by linarith [hx_mem.1]⟩
    have hshift := sl_ivp_shift hab hnegx hmRev_int hwRev_ivp
    have hderiv_rev : -(β + 2 * ∫ z in (-R)..R, m z * w z) +
        2 * ∫ z in (-R)..(-x), mRev z * wRev z = -w' := by
      have hcomp := intervalIntegral.integral_comp_neg (fun z => m z * w z) (a := -R) (b := -x)
      simp only [neg_neg] at hcomp
      have hsub : (∫ z in (-R)..(-x), mRev z * wRev z) = ∫ z in x..R, m z * w z := hcomp
      rw [hsub]
      have hwm := isSLIVP_mul_integrableOn hm_int hw_ivp.1
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_on_sub hwm (Set.left_mem_Icc.mpr hab) hx_mem)
        (intervalIntegrable_on_sub hwm hx_mem (Set.right_mem_Icc.mpr hab))
      dsimp only [w']; linarith
    rw [hderiv_rev] at hshift
    have hm_xR := hmRev_int.mono_set (Set.Icc_subset_Icc_left hnegx.1)
    have hge := sl_ivp_nonneg_ge hnegx.2 (fun z => hm_nonneg (-z)) hm_xR
      (by simpa [wRev] using hw_nn x hx_mem) (by linarith) hshift
    have h1 := hshift.2 R (Set.right_mem_Icc.mpr hnegx.2)
    have hwRevR : wRev R = 1 := by simpa [wRev] using hwL
    have hwRev_negx : wRev (-x) = w x := by simp [wRev]
    rw [hwRevR, hwRev_negx] at h1
    have hnxp1 : -x + 1 ∈ Set.Icc (-x) R := ⟨by linarith, by linarith [hxm1.1]⟩
    have hi := isSLIVP_kernel_integrableOn (y := R) hm_xR hshift.1
    have hint_sub : (∫ z in (-x)..(-x + 1), (R - z) * mRev z * wRev z) ≤
        ∫ z in (-x)..R, (R - z) * mRev z * wRev z := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_on_sub hi (Set.left_mem_Icc.mpr hnegx.2) hnxp1)
        (intervalIntegrable_on_sub hi hnxp1 (Set.right_mem_Icc.mpr hnegx.2))
      have hnn : 0 ≤ ∫ z in (-x + 1)..R, (R - z) * mRev z * wRev z :=
        intervalIntegral.integral_nonneg hnxp1.2 fun z hz =>
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (hm_nonneg (-z)))
            (hw_nn (-z) ⟨by linarith [hz.2], by linarith [hz.1, hnegx.1]⟩)
      linarith
    have hwx_nn : 0 ≤ w x := hw_nn x hx_mem
    have hint_lb : (R - |x| - 1) * w x * (∫ z in (-x)..(-x + 1), mRev z) ≤
        ∫ z in (-x)..(-x + 1), (R - z) * mRev z * wRev z := by
      have hhm := intervalIntegrable_on_sub hmRev_int hnegx ⟨le_trans hnegx.1 hnxp1.1, hnxp1.2⟩
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith) (hhm.const_mul _)
        (intervalIntegrable_on_sub hi (Set.left_mem_Icc.mpr hnegx.2) hnxp1) fun z hz => ?_
      have hwz_ge : w x ≤ wRev z := by
        have := hge z ⟨hz.1, le_trans hz.2 hnxp1.2⟩
        rw [hwRev_negx] at this
        nlinarith [hz.1]
      have hRz : R - |x| - 1 ≤ R - z := by
        have : -x ≤ |x| := neg_le_abs x
        linarith [hz.2]
      have hRz_nn : 0 ≤ R - |x| - 1 := by linarith
      have hmz_nn : 0 ≤ mRev z := hm_nonneg (-z)
      calc (R - |x| - 1) * w x * mRev z
          = (R - |x| - 1) * mRev z * w x := by ring
        _ ≤ (R - z) * mRev z * wRev z :=
            mul_le_mul (mul_le_mul_of_nonneg_right hRz hmz_nn) hwz_ge hwx_nn
              (mul_nonneg (by linarith [hz.2, hnxp1.2]) hmz_nn)
    have hmRev_eq : (∫ z in (-x)..(-x + 1), mRev z) = ∫ z in (x - 1)..x, m z := by
      have hcomp := intervalIntegral.integral_comp_neg m (a := -x) (b := -x + 1)
      have h1 : -(-x + 1) = x - 1 := by ring
      have h2 : -(-x) = x := by ring
      rw [h1, h2] at hcomp
      exact hcomp
    rw [hmRev_eq] at hint_lb
    have hmin_le : min (∫ z in x..(x + 1), m z) (∫ z in (x - 1)..x, m z) ≤ ∫ z in (x - 1)..x, m z :=
      min_le_right _ _
    have hfac_nn : 0 ≤ w x * (2 * (R - |x| - 1)) := by
      have : 0 ≤ R - |x| - 1 := by linarith
      positivity
    have hlin : 0 ≤ w x + (-w') * (R - -x) := by nlinarith [hnegx.2]
    nlinarith
end
end M1
namespace M2
open MeasureTheory Filter Topology M1
open scoped ENNReal NNReal
noncomputable section
lemma integral_pos_of_pos {m : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hm_pos : ∀ y, 0 < m y) (hm_int : IntegrableOn m (Set.Icc a b) volume) :
    0 < ∫ z in a..b, m z := by
  rw [intervalIntegral.integral_of_le hab.le]
  have hint : IntegrableOn m (Set.Ioc a b) volume := hm_int.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] m := ae_of_all _ fun z => (hm_pos z).le
  by_contra hle
  push Not at hle
  have h0 : ∫ z in Set.Ioc a b, m z = 0 :=
    le_antisymm hle (integral_nonneg_of_ae hnn)
  have hae : m =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp h0
  have hmeas_zero : volume (Set.Ioc a b) = 0 := by
    have hsub : Set.Ioc a b ⊆ {z | m z ≠ 0} := fun z _ => (hm_pos z).ne'
    have h1 : (volume.restrict (Set.Ioc a b)) {z | m z ≠ 0} = 0 := by
      rw [← ae_iff]; exact hae
    have h2 : volume (Set.Ioc a b) ≤ (volume.restrict (Set.Ioc a b)) {z | m z ≠ 0} := by
      rw [Measure.restrict_apply' measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
    exact le_bot_iff.mp (h2.trans h1.le)
  rw [Real.volume_Ioc] at hmeas_zero
  exact absurd (ENNReal.ofReal_eq_zero.mp hmeas_zero) (by linarith)
lemma integrableOn_neg_loc {m : ℝ → ℝ}
    (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) (a b : ℝ) :
    IntegrableOn (fun z => m (-z)) (Set.Icc a b) volume := by
  have hind : Integrable (Set.indicator (Set.Icc (-b) (-a)) m) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hm_loc (-b) (-a))
  have hcomp : Integrable (fun z => Set.indicator (Set.Icc (-b) (-a)) m (-z)) volume :=
    hind.comp_neg
  have heq : (fun z => Set.indicator (Set.Icc (-b) (-a)) m (-z)) =
      Set.indicator (Set.Icc a b) (fun z => m (-z)) := by
    funext z
    by_cases hz : z ∈ Set.Icc a b
    · have hz' : -z ∈ Set.Icc (-b) (-a) := ⟨by linarith [hz.2], by linarith [hz.1]⟩
      simp [hz, hz']
    · have hz' : -z ∉ Set.Icc (-b) (-a) := by
        intro h; exact hz ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hz, hz']
  rw [heq] at hcomp
  exact (integrable_indicator_iff measurableSet_Icc).mp hcomp
def IsSLCentered (m : ℝ → ℝ) (R α β : ℝ) (u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Set.Icc (-R) R) ∧
  ∀ y ∈ Set.Icc (-R) R, u y = α + β * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * u z
lemma isSLIVP_of_centered {m u : ℝ → ℝ} {R α β : ℝ} (hR : 0 ≤ R)
    (hm_int : IntegrableOn m (Set.Icc (-R) R) volume) (hu : IsSLCentered m R α β u) :
    IsSLIVP m (-R) R (u (-R)) (β + 2 * ∫ z in (0 : ℝ)..(-R), m z * u z) u := by
  refine ⟨hu.1, fun y hy => ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
  have hnR : -R ∈ Set.Icc (-R) R := ⟨le_rfl, by linarith⟩
  have huL := hu.2 (-R) hnR
  have huy := hu.2 y hy
  have hmu_int := isSLIVP_mul_integrableOn hm_int hu.1
  have hi_y := isSLIVP_kernel_integrableOn (y := y) hm_int hu.1
  have hi_L := isSLIVP_kernel_integrableOn (y := -R) hm_int hu.1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_on_sub hi_y hnR h0)
    (intervalIntegrable_on_sub hi_y h0 hy)
  have hcomb : (∫ z in (-R)..(0 : ℝ), (y - z) * m z * u z) =
      -(∫ z in (0 : ℝ)..(-R), (-R - z) * m z * u z) -
        (y - (-R)) * (∫ z in (0 : ℝ)..(-R), m z * u z) := by
    rw [intervalIntegral.integral_symm 0 (-R), ← intervalIntegral.integral_const_mul]
    have h1 : (∫ z in (0 : ℝ)..(-R), (y - z) * m z * u z) =
        (∫ z in (0 : ℝ)..(-R), (-R - z) * m z * u z) +
          (∫ z in (0 : ℝ)..(-R), (y - -R) * (m z * u z)) := by
      rw [← intervalIntegral.integral_add (intervalIntegrable_on_sub hi_L h0 hnR)
        ((intervalIntegrable_on_sub hmu_int h0 hnR).const_mul (y - -R))]
      congr 1; funext z; ring
    linarith
  have hmul : β * (y - -R) = β * y - β * (-R) := by ring
  linarith
lemma exists_global_sl {m : ℝ → ℝ}
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) (α β : ℝ) :
    ∃ u : ℝ → ℝ, Continuous u ∧
      ∀ y : ℝ, u y = α + β * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * u z := by
  have hex_pos : ∀ n : ℕ, ∃ v : ℝ → ℝ, IsSLIVP m 0 (n : ℝ) α β v := fun n =>
    exists_sl_ivp (Nat.cast_nonneg n) hm_nonneg (hm_loc 0 n) α β
  have hex_neg : ∀ n : ℕ, ∃ v : ℝ → ℝ, IsSLIVP (fun z => m (-z)) 0 (n : ℝ) α (-β) v := fun n =>
    exists_sl_ivp (Nat.cast_nonneg n) (fun z => hm_nonneg (-z)) (integrableOn_neg_loc hm_loc 0 n) α (-β)
  choose vPos hvPos using hex_pos
  choose vNeg hvNeg using hex_neg
  have hpos_compat : ∀ {n k : ℕ}, n ≤ k → ∀ y ∈ Set.Icc (0 : ℝ) n, vPos n y = vPos k y := by
    intro n k hnk
    have hrest : IsSLIVP m 0 (n : ℝ) α β (vPos k) :=
      ⟨(hvPos k).1.mono (Set.Icc_subset_Icc_right (Nat.cast_le.mpr hnk)),
       fun y hy => (hvPos k).2 y ⟨hy.1, le_trans hy.2 (Nat.cast_le.mpr hnk)⟩⟩
    exact sl_ivp_unique (Nat.cast_nonneg n) hm_nonneg (hm_loc 0 n) (hvPos n) hrest
  have hneg_compat : ∀ {n k : ℕ}, n ≤ k → ∀ y ∈ Set.Icc (0 : ℝ) n, vNeg n y = vNeg k y := by
    intro n k hnk
    have hrest : IsSLIVP (fun z => m (-z)) 0 (n : ℝ) α (-β) (vNeg k) :=
      ⟨(hvNeg k).1.mono (Set.Icc_subset_Icc_right (Nat.cast_le.mpr hnk)),
       fun y hy => (hvNeg k).2 y ⟨hy.1, le_trans hy.2 (Nat.cast_le.mpr hnk)⟩⟩
    exact sl_ivp_unique (Nat.cast_nonneg n) (fun z => hm_nonneg (-z))
      (integrableOn_neg_loc hm_loc 0 n) (hvNeg n) hrest
  let u : ℝ → ℝ := fun y => if 0 ≤ y then vPos (Nat.ceil y) y else vNeg (Nat.ceil (-y)) (-y)
  have hu_pos_eq : ∀ (N : ℕ), ∀ y ∈ Set.Icc (0 : ℝ) N, u y = vPos N y := by
    intro N y hy
    simp only [u, if_pos hy.1]
    have hle : Nat.ceil y ≤ N := Nat.ceil_le.mpr hy.2
    exact hpos_compat hle y ⟨hy.1, Nat.le_ceil y⟩
  have hu_neg_eq : ∀ (N : ℕ), ∀ y ∈ Set.Icc (-(N : ℝ)) 0, u y = vNeg N (-y) := by
    intro N y hy
    rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · simp only [u, if_pos le_rfl, neg_zero]
      have h1 := isSLIVP_at_left (Nat.cast_nonneg (Nat.ceil (0 : ℝ))) (hvPos (Nat.ceil (0 : ℝ)))
      have h2 := isSLIVP_at_left (Nat.cast_nonneg N) (hvNeg N)
      rw [h1, h2]
    · simp only [u, if_neg (not_le.mpr hlt)]
      have hle : Nat.ceil (-y) ≤ N := Nat.ceil_le.mpr (by linarith [hy.1])
      exact hneg_compat hle (-y) ⟨by linarith, Nat.le_ceil (-y)⟩
  have hu_cont : Continuous u := by
    rw [continuous_iff_continuousAt]
    intro y
    let N : ℕ := Nat.ceil (|y|) + 1
    have hyN : y ∈ Set.Ioo (-(N : ℝ)) N := by
      have h1 : |y| < (N : ℝ) := by
        have := Nat.le_ceil |y|
        push_cast [N]; linarith
      exact abs_lt.mp h1
    have hcont_pos : ContinuousOn u (Set.Icc 0 (N : ℝ)) :=
      (hvPos N).1.congr (fun z hz => hu_pos_eq N z hz)
    have hcont_neg : ContinuousOn u (Set.Icc (-(N : ℝ)) 0) := by
      have hmap : Set.MapsTo Neg.neg (Set.Icc (-(N : ℝ)) 0) (Set.Icc 0 (N : ℝ)) := fun z hz =>
        ⟨by linarith [hz.2], by linarith [hz.1]⟩
      exact ((hvNeg N).1.comp continuous_neg.continuousOn hmap).congr (fun z hz => hu_neg_eq N z hz)
    have hcont_all : ContinuousOn u (Set.Icc (-(N : ℝ)) (N : ℝ)) := by
      have hunion : Set.Icc (-(N : ℝ)) (N : ℝ) = Set.Icc (-(N : ℝ)) 0 ∪ Set.Icc 0 (N : ℝ) := by
        ext z; simp only [Set.mem_Icc, Set.mem_union]
        constructor
        · intro hz; rcases le_total z 0 with h | h; exact Or.inl ⟨hz.1, h⟩; exact Or.inr ⟨h, hz.2⟩
        · rintro (hz | hz) <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) N]
      rw [hunion]
      exact hcont_neg.union_of_isClosed hcont_pos isClosed_Icc isClosed_Icc
    exact hcont_all.continuousAt (Icc_mem_nhds hyN.1 hyN.2)
  refine ⟨u, hu_cont, fun y => ?_⟩
  let N : ℕ := Nat.ceil (|y|)
  have hy_le : |y| ≤ (N : ℝ) := Nat.le_ceil |y|
  by_cases hy0 : 0 ≤ y
  · have hyN : y ∈ Set.Icc (0 : ℝ) N := ⟨hy0, le_trans (le_abs_self y) hy_le⟩
    rw [hu_pos_eq N y hyN]
    have h := (hvPos N).2 y hyN
    simp only [sub_zero] at h
    rw [h]
    congr 2
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le hy0] at hz
    rw [hu_pos_eq N z ⟨hz.1, le_trans hz.2 hyN.2⟩]
  · push Not at hy0
    have hyN : y ∈ Set.Icc (-(N : ℝ)) 0 := ⟨by linarith [(abs_le.mp hy_le).1], hy0.le⟩
    have hnyN : -y ∈ Set.Icc (0 : ℝ) N := ⟨by linarith, by linarith [hyN.1]⟩
    rw [hu_neg_eq N y hyN]
    have h := (hvNeg N).2 (-y) hnyN
    simp only [sub_zero] at h
    have hcomp : (∫ z in (0 : ℝ)..(-y), (-y - z) * m (-z) * vNeg N z) =
        ∫ w in (0 : ℝ)..y, (y - w) * m w * u w := by
      have h1 := intervalIntegral.integral_comp_neg (fun w => (y - w) * m w * u w) (a := 0) (b := -y)
      simp only [neg_zero, neg_neg] at h1
      rw [intervalIntegral.integral_symm 0 y] at h1
      have h2 : (∫ z in (0 : ℝ)..(-y), (-y - z) * m (-z) * vNeg N z) =
          -(∫ z in (0 : ℝ)..(-y), (y - -z) * m (-z) * u (-z)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun z hz => ?_
        rw [Set.uIcc_of_le hnyN.1] at hz
        have hnz : -z ∈ Set.Icc (-(N : ℝ)) 0 := ⟨by linarith [hz.2, hnyN.2], by linarith [hz.1]⟩
        have hu_eq : u (-z) = vNeg N z := by simpa using hu_neg_eq N (-z) hnz
        rw [hu_eq]; ring
      linarith
    rw [hcomp] at h
    linarith
lemma sl_global_hasDerivAt {m u : ℝ → ℝ}
    (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) {α β : ℝ}
    (hu_cont : Continuous u) (hu : ∀ y, u y = α + β * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * u z)
    (y : ℝ) :
    HasDerivAt u (β + 2 * ∫ z in (0 : ℝ)..y, m z * u z) y := by
  let R : ℝ := |y| + 1
  have hR : 0 ≤ R := by linarith [abs_nonneg y]
  have hy_in : y ∈ Set.Ioo (-R) R := abs_lt.mp (by dsimp only [R]; linarith)
  have hcent : IsSLCentered m R α β u := ⟨hu_cont.continuousOn, fun w _ => hu w⟩
  have hivp := isSLIVP_of_centered hR (hm_loc (-R) R) hcent
  have hder := isSLIVP_hasDerivAt (hm_loc (-R) R) hivp hy_in
  have hmu_int := isSLIVP_mul_integrableOn (hm_loc (-R) R) hu_cont.continuousOn
  have h0 : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
  have hnR : -R ∈ Set.Icc (-R) R := ⟨le_rfl, by linarith⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_on_sub hmu_int hnR h0)
    (intervalIntegrable_on_sub hmu_int h0 ⟨hy_in.1.le, hy_in.2.le⟩)
  have hsymm := intervalIntegral.integral_symm 0 (-R) (f := fun z => m z * u z) (μ := volume)
  have heq : β + 2 * (∫ z in (0 : ℝ)..(-R), m z * u z) + 2 * (∫ z in (-R)..y, m z * u z) =
      β + 2 * (∫ z in (0 : ℝ)..y, m z * u z) := by linarith
  rwa [heq] at hder
end
end M2
namespace M3
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
noncomputable section
abbrev browFilt {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (r : Set.Iic u) => B r.val ω) inferInstance
lemma browFilt_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hB_meas : ∀ t, Measurable (B t)) (u : ℝ≥0) :
    browFilt B u ≤ mΩ := by
  have hm : Measurable (fun ω (r : Set.Iic u) => B r.val ω) :=
    measurable_pi_lambda _ fun r => hB_meas r.val
  exact hm.comap_le
lemma browFilt_mono {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {u v : ℝ≥0} (huv : u ≤ v) :
    browFilt B u ≤ browFilt B v := by
  let rest : (Set.Iic v → ℝ) → (Set.Iic u → ℝ) := fun f r => f ⟨r.val, le_trans r.property huv⟩
  have hrest : Measurable rest := measurable_pi_lambda _ fun r => measurable_pi_apply _
  have hcomp : (fun ω (r : Set.Iic u) => B r.val ω) = rest ∘ (fun ω (r : Set.Iic v) => B r.val ω) := rfl
  rw [browFilt, browFilt, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hrest.comap_le
lemma measurable_browFilt_eval {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {u r : ℝ≥0} (hru : r ≤ u) :
    @Measurable Ω ℝ (browFilt B u) _ (B r) := by
  have h1 : @Measurable Ω (Set.Iic u → ℝ) (browFilt B u) _ (fun ω (t : Set.Iic u) => B t.val ω) :=
    comap_measurable _
  exact (measurable_pi_apply (⟨r, hru⟩ : Set.Iic u)).comp h1
private lemma measurable_uncurry_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (u : ℝ≥0) (hB_meas : ∀ r ≤ u, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω)) :
    Measurable (fun p : ℝ × Ω => B (min p.1.toNNReal u) p.2) := by
  let approx : ℕ → ℝ × Ω → ℝ := fun n p =>
    B (min ((⌊(2 : ℝ) ^ n * max p.1 0⌋₊ : ℝ) / (2 : ℝ) ^ n).toNNReal u) p.2
  have happrox_meas : ∀ n, Measurable (approx n) := by
    intro n
    let kFn : ℝ → ℕ := fun t => ⌊(2 : ℝ) ^ n * max t 0⌋₊
    have hk_meas : Measurable kFn :=
      Nat.measurable_floor.comp (measurable_const.mul (measurable_id.max measurable_const))
    let q : ℕ → ℝ≥0 := fun k => min (((k : ℝ) / (2 : ℝ) ^ n).toNNReal) u
    have hstep : ∀ k : ℕ, Measurable (B (q k)) :=
      fun k => hB_meas (q k) (min_le_right _ _)
    have heq : approx n = fun p => B (q (kFn p.1)) p.2 := rfl
    rw [heq]
    intro s hs
    have hpre : (fun p : ℝ × Ω => B (q (kFn p.1)) p.2) ⁻¹' s =
        ⋃ k : ℕ, (kFn ⁻¹' {k}) ×ˢ (B (q k) ⁻¹' s) := by
      ext ⟨t, ω⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun k => (hk_meas (measurableSet_singleton k)).prod (hstep k hs)
  have hlim : ∀ p : ℝ × Ω, Tendsto (fun n => approx n p) atTop (𝓝 (B (min p.1.toNNReal u) p.2)) := by
    intro ⟨t, ω⟩
    refine (hB_cont ω).continuousAt.tendsto.comp ?_
    have hreal : Tendsto (fun n : ℕ => ((⌊(2 : ℝ) ^ n * max t 0⌋₊ : ℝ) / (2 : ℝ) ^ n)) atTop (𝓝 (max t 0)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
      refine ⟨N, fun n hn => ?_⟩
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hfl1 : (⌊(2 : ℝ) ^ n * max t 0⌋₊ : ℝ) ≤ (2 : ℝ) ^ n * max t 0 :=
        Nat.floor_le (mul_nonneg h2pos.le (le_max_right _ _))
      have hfl2 : (2 : ℝ) ^ n * max t 0 < (⌊(2 : ℝ) ^ n * max t 0⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdist : |(⌊(2 : ℝ) ^ n * max t 0⌋₊ : ℝ) / (2 : ℝ) ^ n - max t 0| ≤ (1 / 2 : ℝ) ^ n := by
        rw [abs_le]
        have h1 : (⌊(2 : ℝ) ^ n * max t 0⌋₊ : ℝ) / (2 : ℝ) ^ n ≤ max t 0 :=
          (div_le_iff₀ h2pos).mpr (by linarith)
        have h2 : max t 0 - (1 / 2 : ℝ) ^ n < (⌊(2 : ℝ) ^ n * max t 0⌋₊ : ℝ) / (2 : ℝ) ^ n := by
          rw [lt_div_iff₀ h2pos, sub_mul, one_div, inv_pow, inv_mul_cancel₀ h2pos.ne']
          linarith
        exact ⟨by linarith, by linarith⟩
      have hN' := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hdist hN'
    have hnn : Tendsto (fun n : ℕ => ((⌊(2 : ℝ) ^ n * max t 0⌋₊ : ℝ) / (2 : ℝ) ^ n).toNNReal) atTop
        (𝓝 (max t 0).toNNReal) :=
      (continuous_real_toNNReal.tendsto _).comp hreal
    have hmax : (max t 0).toNNReal = t.toNNReal := by
      ext; simp [Real.coe_toNNReal']
    rw [hmax] at hnn
    exact hnn.min tendsto_const_nhds
  exact measurable_of_tendsto_metrizable' atTop happrox_meas (tendsto_pi_nhds.mpr hlim)
lemma measurable_B_uncurry_on_Icc {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ ω, Continuous (fun t => B t ω)) (u : ℝ≥0) :
    @Measurable (ℝ × Ω) ℝ (@Prod.instMeasurableSpace ℝ Ω inferInstance (browFilt B u)) _
      (fun p => B (min p.1.toNNReal u) p.2) :=
  @measurable_uncurry_of_continuous Ω (browFilt B u) B u (fun _ h => measurable_browFilt_eval h) hB_cont
lemma measurable_B_uncurry {Ω : Type*} [mΩ : MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hB_meas : ∀ t, Measurable (B t)) (hB_cont : ∀ ω, Continuous (fun t => B t ω)) :
    Measurable (fun p : ℝ × Ω => B p.1.toNNReal p.2) := by
  have happrox_meas : ∀ n : ℕ, Measurable (fun p : ℝ × Ω => B (min p.1.toNNReal (n : ℝ≥0)) p.2) := fun n =>
    (measurable_B_uncurry_on_Icc hB_cont (n : ℝ≥0)).mono
      (sup_le_sup_left (MeasurableSpace.comap_mono (browFilt_le hB_meas (n : ℝ≥0))) _) le_rfl
  refine measurable_of_tendsto_metrizable' atTop happrox_meas (tendsto_pi_nhds.mpr fun ⟨t, ω⟩ => ?_)
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (max t 0)) fun n hn => ?_
  have hle : t.toNNReal ≤ (n : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal', NNReal.coe_natCast]
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
  rw [min_eq_left hle]
lemma setIntegral_brownian_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (x : ℝ) (u h : ℝ≥0) {E : Set Ω} (hE : @MeasurableSet Ω (browFilt B u) E)
    {H : ℝ → ℝ} (hH_meas : Measurable H) (hH_bdd : ∃ C, ∀ z, |H z| ≤ C) :
    (∫ ω in E, H (x + B (u + h) ω) ∂P) =
      ∫ ω in E, (∫ z, H (x + B u ω + z) ∂(gaussianReal 0 h)) ∂P := by
  obtain ⟨S, hS_meas, rfl⟩ := hE
  let pathU : Ω → (Set.Iic u → ℝ) := fun ω r => B r.val ω
  have hpathU_meas : Measurable pathU := measurable_pi_lambda _ fun r => hB_meas r.val
  let φ : (Set.Iic u → ℝ) → ℝ × ℝ := fun f => (Set.indicator S (fun _ => (1 : ℝ)) f, f ⟨u, Set.self_mem_Iic⟩)
  have hφ_meas : Measurable φ :=
    (measurable_const.indicator hS_meas).prodMk (measurable_pi_apply (⟨u, Set.self_mem_Iic⟩ : Set.Iic u))
  let X : Ω → ℝ × ℝ := φ ∘ pathU
  let Y : Ω → ℝ := fun ω => B (u + h) ω - B u ω
  have hX_meas : Measurable X := hφ_meas.comp hpathU_meas
  have hY_meas : Measurable Y := (hB_meas (u + h)).sub (hB_meas u)
  have hind_YX : IndepFun Y X P :=
    (hB.toIsPreBrownianReal.indepFun_shift u).comp (measurable_pi_apply h) hφ_meas
  have hind_XY : IndepFun X Y P := hind_YX.symm
  have hY_law : HasLaw Y (gaussianReal 0 h) P := (hB.toIsPreBrownianReal.shift u).hasLaw_eval h
  have hprod_map : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (gaussianReal 0 h) := by
    rw [hind_XY.map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable, hY_law.map_eq]
  have hE_meas : MeasurableSet (pathU ⁻¹' S) := hS_meas.preimage hpathU_meas
  let F : (ℝ × ℝ) × ℝ → ℝ := fun p => p.1.1 * H (x + p.1.2 + p.2)
  have hF_meas : Measurable F :=
    (measurable_fst.comp measurable_fst).mul
      (hH_meas.comp (((measurable_const.add (measurable_snd.comp measurable_fst)).add measurable_snd)))
  obtain ⟨C, hC⟩ := hH_bdd
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hF_int : Integrable F ((P.map X).prod (gaussianReal 0 h)) := by
    have hX1_bdd : ∀ᵐ p ∂((P.map X).prod (gaussianReal 0 h)), ‖F p‖ ≤ C := by
      have h1 : ∀ᵐ a ∂(P.map X), |a.1| ≤ 1 := by
        rw [ae_map_iff hX_meas.aemeasurable (measurableSet_le measurable_fst.abs measurable_const)]
        refine ae_of_all _ fun ω => ?_
        dsimp only [X, Function.comp_apply, φ]
        by_cases hmem : pathU ω ∈ S <;> simp [hmem]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      calc |p.1.1| * |H (x + p.1.2 + p.2)| ≤ 1 * C :=
            mul_le_mul hp (hC _) (abs_nonneg _) zero_le_one
        _ = C := one_mul C
    exact Integrable.of_bound hF_meas.aestronglyMeasurable C hX1_bdd
  have hLHS : (∫ ω in pathU ⁻¹' S, H (x + B (u + h) ω) ∂P) =
      ∫ p, F p ∂(P.map (fun ω => (X ω, Y ω))) := by
    rw [integral_map (hX_meas.prodMk hY_meas).aemeasurable
      (hprod_map ▸ hF_int.aestronglyMeasurable)]
    rw [← integral_indicator hE_meas]
    congr 1; funext ω
    by_cases hmem : pathU ω ∈ S
    · simp only [Set.mem_preimage, hmem, Set.indicator_of_mem, F, X, Y, Function.comp_apply, φ,
        one_mul]
      congr 1; ring
    · simp only [Set.mem_preimage, hmem, not_false_eq_true, Set.indicator_of_notMem, F, X,
        Function.comp_apply, φ, zero_mul]
  rw [hLHS, hprod_map, integral_prod F hF_int]
  have hinner_meas : StronglyMeasurable (fun a : ℝ × ℝ => ∫ z, F (a, z) ∂(gaussianReal 0 h)) :=
    hF_meas.stronglyMeasurable.integral_prod_right'
  have hRHS : (∫ a, (∫ z, F (a, z) ∂(gaussianReal 0 h)) ∂(P.map X)) =
      ∫ ω, (∫ z, F (X ω, z) ∂(gaussianReal 0 h)) ∂P :=
    integral_map hX_meas.aemeasurable hinner_meas.aestronglyMeasurable
  rw [hRHS, ← integral_indicator hE_meas]
  congr 1; funext ω
  by_cases hmem : pathU ω ∈ S
  · simp only [Set.mem_preimage, hmem, Set.indicator_of_mem, F, X, Function.comp_apply, φ, one_mul, pathU]
  · simp only [Set.mem_preimage, hmem, not_false_eq_true, Set.indicator_of_notMem, F, X,
      Function.comp_apply, φ, zero_mul, integral_zero]
lemma setIntegral_brownian_increment_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (u h : ℝ≥0) {E : Set Ω} (hE : @MeasurableSet Ω (browFilt B u) E) :
    (∫ ω in E, (B (u + h) ω - B u ω) ∂P) = 0 := by
  obtain ⟨S, hS_meas, rfl⟩ := hE
  let pathU : Ω → (Set.Iic u → ℝ) := fun ω r => B r.val ω
  have hpathU_meas : Measurable pathU := measurable_pi_lambda _ fun r => hB_meas r.val
  let φ : (Set.Iic u → ℝ) → ℝ := Set.indicator S (fun _ => (1 : ℝ))
  have hφ_meas : Measurable φ := measurable_const.indicator hS_meas
  let X : Ω → ℝ := φ ∘ pathU
  let Y : Ω → ℝ := fun ω => B (u + h) ω - B u ω
  have hX_meas : Measurable X := hφ_meas.comp hpathU_meas
  have hY_meas : Measurable Y := (hB_meas (u + h)).sub (hB_meas u)
  have hind : IndepFun X Y P :=
    ((hB.toIsPreBrownianReal.indepFun_shift u).comp (measurable_pi_apply h) hφ_meas).symm
  have hE_meas : MeasurableSet (pathU ⁻¹' S) := hS_meas.preimage hpathU_meas
  rw [← integral_indicator hE_meas]
  have heq : Set.indicator (pathU ⁻¹' S) Y = X * Y := by
    funext ω; by_cases hmem : pathU ω ∈ S <;> simp [X, φ, hmem]
  rw [heq, hind.integral_mul_eq_mul_integral hX_meas.aestronglyMeasurable hY_meas.aestronglyMeasurable]
  have hY_zero : ∫ ω, Y ω ∂P = 0 := by
    rw [((hB.toIsPreBrownianReal.shift u).hasLaw_eval h).integral_eq, integral_id_gaussianReal]
  rw [hY_zero, mul_zero]
lemma setIntegral_brownian_sq_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (u h : ℝ≥0) {E : Set Ω} (hE : @MeasurableSet Ω (browFilt B u) E) :
    (∫ ω in E, (B (u + h) ω ^ 2 - B u ω ^ 2) ∂P) = (h : ℝ) * P.real E := by
  obtain ⟨S, hS_meas, rfl⟩ := hE
  let pathU : Ω → (Set.Iic u → ℝ) := fun ω r => B r.val ω
  have hpathU_meas : Measurable pathU := measurable_pi_lambda _ fun r => hB_meas r.val
  let Y : Ω → ℝ := fun ω => B (u + h) ω - B u ω
  have hY_meas : Measurable Y := (hB_meas (u + h)).sub (hB_meas u)
  have hY_law : HasLaw Y (gaussianReal 0 h) P := (hB.toIsPreBrownianReal.shift u).hasLaw_eval h
  have hE_meas : MeasurableSet (pathU ⁻¹' S) := hS_meas.preimage hpathU_meas
  have hsplit : ∀ ω, B (u + h) ω ^ 2 - B u ω ^ 2 = 2 * (B u ω * Y ω) + Y ω ^ 2 := by
    intro ω; dsimp only [Y]; ring
  simp_rw [hsplit]
  have hX1_meas : Measurable (fun ω => Set.indicator (pathU ⁻¹' S) (B u) ω) :=
    (hB_meas u).indicator hE_meas
  have hX1_ind : IndepFun (fun ω => Set.indicator (pathU ⁻¹' S) (B u) ω) Y P := by
    let φ1 : (Set.Iic u → ℝ) → ℝ := fun f => Set.indicator S (fun g => g ⟨u, Set.self_mem_Iic⟩) f
    have hφ1 : Measurable φ1 := (measurable_pi_apply ⟨u, Set.self_mem_Iic⟩).indicator hS_meas
    have h1 := ((hB.toIsPreBrownianReal.indepFun_shift u).comp (measurable_pi_apply h) hφ1).symm
    have heq : φ1 ∘ pathU = fun ω => Set.indicator (pathU ⁻¹' S) (B u) ω := by
      funext ω; by_cases hm : pathU ω ∈ S <;> simp [φ1, pathU, hm]
    rwa [heq] at h1
  have hX2_ind : IndepFun (fun ω => Set.indicator (pathU ⁻¹' S) (fun _ => (1 : ℝ)) ω) (fun ω => Y ω ^ 2) P := by
    let φ2 : (Set.Iic u → ℝ) → ℝ := Set.indicator S (fun _ => (1 : ℝ))
    have hφ2 : Measurable φ2 := measurable_const.indicator hS_meas
    have h1 := ((hB.toIsPreBrownianReal.indepFun_shift u).comp
      ((measurable_id.pow_const 2).comp (measurable_pi_apply h)) hφ2).symm
    have heq : φ2 ∘ pathU = fun ω => Set.indicator (pathU ⁻¹' S) (fun _ => (1 : ℝ)) ω := by
      funext ω; by_cases hm : pathU ω ∈ S <;> simp [φ2, pathU, hm]
    rwa [heq] at h1
  have hBu_L2 : MemLp (B u) 2 P := (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hY_L2 : MemLp Y 2 P := hY_law.hasGaussianLaw.memLp_two
  have hint_cross : IntegrableOn (fun ω => 2 * (B u ω * Y ω)) (pathU ⁻¹' S) P :=
    (hBu_L2.integrable_mul hY_L2).const_mul 2 |>.integrableOn
  have hint_sq : IntegrableOn (fun ω => Y ω ^ 2) (pathU ⁻¹' S) P := by
    have : (fun ω => Y ω ^ 2) = fun ω => Y ω * Y ω := by funext ω; ring
    rw [this]; exact (hY_L2.integrable_mul hY_L2).integrableOn
  rw [integral_add hint_cross hint_sq, integral_const_mul]
  have hcross_zero : (∫ ω in pathU ⁻¹' S, B u ω * Y ω ∂P) = 0 := by
    rw [← integral_indicator hE_meas]
    have heq : Set.indicator (pathU ⁻¹' S) (fun ω => B u ω * Y ω) =
        (fun ω => Set.indicator (pathU ⁻¹' S) (B u) ω) * Y := by
      funext ω; by_cases hm : pathU ω ∈ S <;> simp [hm]
    rw [heq, hX1_ind.integral_mul_eq_mul_integral hX1_meas.aestronglyMeasurable hY_meas.aestronglyMeasurable,
      hY_law.integral_eq, integral_id_gaussianReal, mul_zero]
  have hsq_eq : (∫ ω in pathU ⁻¹' S, Y ω ^ 2 ∂P) = (h : ℝ) * P.real (pathU ⁻¹' S) := by
    rw [← integral_indicator hE_meas]
    have heq : Set.indicator (pathU ⁻¹' S) (fun ω => Y ω ^ 2) =
        (fun ω => Set.indicator (pathU ⁻¹' S) (fun _ => (1 : ℝ)) ω) * (fun ω => Y ω ^ 2) := by
      funext ω; by_cases hm : pathU ω ∈ S <;> simp [hm]
    rw [heq, hX2_ind.integral_mul_eq_mul_integral
      (measurable_const.indicator hE_meas).aestronglyMeasurable (hY_meas.pow_const 2).aestronglyMeasurable]
    have h1 : (∫ ω, Set.indicator (pathU ⁻¹' S) (fun _ => (1 : ℝ)) ω ∂P) = P.real (pathU ⁻¹' S) := by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_one]
    have h2 : (∫ ω, Y ω ^ 2 ∂P) = (h : ℝ) := by
      have hvar := variance_fun_id_gaussianReal (μ := 0) (v := h)
      have hvar' : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 h) = (h : ℝ) := by
        rw [variance_eq_integral (X := fun x : ℝ => x) aemeasurable_id] at hvar
        simpa [integral_id_gaussianReal] using hvar
      have hmap : ∫ ω, Y ω ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 h) := by
        rw [← hY_law.map_eq]
        exact (integral_map hY_meas.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
      rw [hmap, hvar']
    rw [h1, h2, mul_comm]
  rw [hcross_zero, mul_zero, zero_add, hsq_eq]
lemma stein_gaussianReal {f f' : ℝ → ℝ}
    (hf_deriv : ∀ w, HasDerivAt f (f' w) w) (hf'_cont : Continuous f')
    (hf_bdd : ∃ C, ∀ w, |f w| ≤ C) (hf'_bdd : ∃ C, ∀ w, |f' w| ≤ C) :
    (∫ w, w * f w ∂(gaussianReal 0 1)) = ∫ w, f' w ∂(gaussianReal 0 1) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  have hfact : ∀ g : ℝ → ℝ, (∫ w, (√(2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / 2)) * g w) =
      (√(2 * Real.pi))⁻¹ * ∫ w, Real.exp (-(w ^ 2 / 2)) * g w := by
    intro g
    rw [← integral_const_mul]
    congr 1; funext w; ring
  have heqL : (fun w => (√(2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) * (w * f w)) =
      fun w => (√(2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / 2)) * (w * f w) := by
    funext w; ring_nf
  have heqR : (fun w => (√(2 * Real.pi))⁻¹ * Real.exp (-w ^ 2 / 2) * f' w) =
      fun w => (√(2 * Real.pi))⁻¹ * Real.exp (-(w ^ 2 / 2)) * f' w := by
    funext w; ring_nf
  rw [heqL, heqR, hfact, hfact]
  congr 1
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨Cf', hCf'⟩ := hf'_bdd
  have hCf_nn : 0 ≤ Cf := le_trans (abs_nonneg _) (hCf 0)
  have hCf'_nn : 0 ≤ Cf' := le_trans (abs_nonneg _) (hCf' 0)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun w => (hf_deriv w).continuousAt
  have hIBP_R : ∀ R : ℝ,
      (∫ w in (-R)..R, Real.exp (-(w ^ 2 / 2)) * f' w) -
        (∫ w in (-R)..R, Real.exp (-(w ^ 2 / 2)) * (w * f w)) =
      Real.exp (-(R ^ 2 / 2)) * f R - Real.exp (-((-R) ^ 2 / 2)) * f (-R) := by
    intro R
    have hd : ∀ w, HasDerivAt (fun x => Real.exp (-(x ^ 2 / 2)) * f x)
        (Real.exp (-(w ^ 2 / 2)) * f' w - Real.exp (-(w ^ 2 / 2)) * (w * f w)) w := by
      intro w
      have h1 : HasDerivAt (fun x => -(x ^ 2 / 2)) (-w) w :=
        (((hasDerivAt_pow 2 w).div_const 2).neg).congr_deriv (by norm_num)
      exact (h1.exp.mul (hf_deriv w)).congr_deriv (by ring)
    have hc1 : Continuous (fun w => Real.exp (-(w ^ 2 / 2)) * f' w) :=
      (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).mul hf'_cont
    have hc2 : Continuous (fun w => Real.exp (-(w ^ 2 / 2)) * (w * f w)) :=
      (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).mul (continuous_id.mul hf_cont)
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hd w)
      ((hc1.sub hc2).intervalIntegrable (-R) R)
  have hexp_int : Integrable (fun w : ℝ => Real.exp (-(w ^ 2 / 2))) volume := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine h.congr (ae_of_all _ fun w => ?_); ring_nf
  have hexp_w_int : Integrable (fun w : ℝ => |w| * Real.exp (-(w ^ 2 / 2))) volume := by
    have hq : Integrable (fun w : ℝ => Real.exp (-(w ^ 2 / 4))) volume := by
      have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
      refine h.congr (ae_of_all _ fun w => ?_); ring_nf
    refine hq.mono'
      (continuous_abs.mul (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg)).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    have h1 : |w| ≤ 1 + w ^ 2 / 4 := by
      have : 0 ≤ (|w| - 2) ^ 2 := sq_nonneg _
      have hsq : |w| ^ 2 = w ^ 2 := sq_abs w
      nlinarith
    have h2 : 1 + w ^ 2 / 4 ≤ Real.exp (w ^ 2 / 4) := by linarith [Real.add_one_le_exp (w ^ 2 / 4)]
    have h3 : |w| ≤ Real.exp (w ^ 2 / 4) := le_trans h1 h2
    calc |w| * Real.exp (-(w ^ 2 / 2))
        ≤ Real.exp (w ^ 2 / 4) * Real.exp (-(w ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = Real.exp (-(w ^ 2 / 4)) := by rw [← Real.exp_add]; congr 1; ring
  have hint1 : Integrable (fun w : ℝ => Real.exp (-(w ^ 2 / 2)) * f' w) volume := by
    refine (hexp_int.const_mul Cf').mono'
      ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).mul hf'_cont).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm Cf']
    exact mul_le_mul_of_nonneg_left (hCf' w) (Real.exp_pos _).le
  have hint2 : Integrable (fun w : ℝ => Real.exp (-(w ^ 2 / 2)) * (w * f w)) volume := by
    refine (hexp_w_int.const_mul Cf).mono'
      ((Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).mul
        (continuous_id.mul hf_cont)).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(w ^ 2 / 2)) * (|w| * |f w|)
        ≤ Real.exp (-(w ^ 2 / 2)) * (|w| * Cf) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hCf w) (abs_nonneg _)) (Real.exp_pos _).le
      _ = Cf * (|w| * Real.exp (-(w ^ 2 / 2))) := by ring
  have hL : Tendsto (fun R : ℝ => ∫ w in (-R)..R, Real.exp (-(w ^ 2 / 2)) * f' w) atTop
      (𝓝 (∫ w, Real.exp (-(w ^ 2 / 2)) * f' w)) :=
    intervalIntegral_tendsto_integral hint1 tendsto_neg_atTop_atBot tendsto_id
  have hR : Tendsto (fun R : ℝ => ∫ w in (-R)..R, Real.exp (-(w ^ 2 / 2)) * (w * f w)) atTop
      (𝓝 (∫ w, Real.exp (-(w ^ 2 / 2)) * (w * f w))) :=
    intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have hbdry : Tendsto (fun R : ℝ => Real.exp (-(R ^ 2 / 2)) * f R -
      Real.exp (-((-R) ^ 2 / 2)) * f (-R)) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun R : ℝ => Real.exp (-(R ^ 2 / 2))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_atBot]
      intro M
      refine Filter.eventually_atTop.mpr ⟨max (2 * |M| + 1) 1, fun R hR => ?_⟩
      have h1 : 1 ≤ R := le_trans (le_max_right _ _) hR
      have h2 : 2 * |M| + 1 ≤ R := le_trans (le_max_left _ _) hR
      have hsq : R ≤ R ^ 2 := by nlinarith
      have hM : -|M| ≤ M := neg_abs_le M
      linarith
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_)
      (by simpa using hexp0.const_mul (2 * Cf))
    rw [sub_zero, Real.norm_eq_abs, neg_sq]
    calc |Real.exp (-(R ^ 2 / 2)) * f R - Real.exp (-(R ^ 2 / 2)) * f (-R)|
        ≤ |Real.exp (-(R ^ 2 / 2)) * f R| + |Real.exp (-(R ^ 2 / 2)) * f (-R)| := abs_sub _ _
      _ = Real.exp (-(R ^ 2 / 2)) * |f R| + Real.exp (-(R ^ 2 / 2)) * |f (-R)| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ Real.exp (-(R ^ 2 / 2)) * Cf + Real.exp (-(R ^ 2 / 2)) * Cf :=
          add_le_add (mul_le_mul_of_nonneg_left (hCf R) (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left (hCf (-R)) (Real.exp_pos _).le)
      _ = 2 * Cf * Real.exp (-(R ^ 2 / 2)) := by ring
  have hdiff_zero : (∫ w, Real.exp (-(w ^ 2 / 2)) * f' w) -
      (∫ w, Real.exp (-(w ^ 2 / 2)) * (w * f w)) = 0 :=
    tendsto_nhds_unique (hL.sub hR) (by simpa [hIBP_R] using hbdry)
  linarith
lemma integral_gaussianReal_eq_std {r : ℝ≥0} {F : ℝ → ℝ} (hF : Measurable F) :
    (∫ z, F z ∂(gaussianReal 0 r)) = ∫ w, F (Real.sqrt (r : ℝ) * w) ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun w => Real.sqrt (r : ℝ) * w) = gaussianReal 0 r := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg r)]
  rw [← hmap]
  exact integral_map (measurable_const.mul measurable_id).aemeasurable hF.aestronglyMeasurable
lemma gaussian_heat_eq {g g' g'' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hg''_cont : Continuous g'')
    (hbdd : ∃ C, ∀ z, |g z| ≤ C ∧ |g' z| ≤ C ∧ |g'' z| ≤ C)
    (y : ℝ) (h : ℝ≥0) :
    (∫ z, g (y + z) ∂(gaussianReal 0 h)) - g y =
      (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..(h : ℝ),
        ∫ z, g'' (y + z) ∂(gaussianReal 0 r.toNNReal) := by
  obtain ⟨C, hC⟩ := hbdd
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0).1
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  have hg'_cont : Continuous g' := continuous_iff_continuousAt.mpr fun z => (hg' z).continuousAt
  let γ : Measure ℝ := gaussianReal 0 1
  let Φ : ℝ → ℝ := fun r => ∫ w, g (y + Real.sqrt r * w) ∂γ
  let Ψ : ℝ → ℝ := fun r => (1 / 2 : ℝ) * ∫ w, g'' (y + Real.sqrt r * w) ∂γ
  have hΦ_eq : ∀ r : ℝ≥0, Φ (r : ℝ) = ∫ z, g (y + z) ∂(gaussianReal 0 r) := fun r =>
    (integral_gaussianReal_eq_std (hg_cont.comp (continuous_const.add continuous_id)).measurable).symm
  have hΨ_eq : ∀ r : ℝ, 0 ≤ r →
      Ψ r = (1 / 2 : ℝ) * ∫ z, g'' (y + z) ∂(gaussianReal 0 r.toNNReal) := by
    intro r hr
    dsimp only [Ψ]
    congr 1
    have h1 := integral_gaussianReal_eq_std (r := r.toNNReal) (F := fun z => g'' (y + z))
      (hg''_cont.comp (continuous_const.add continuous_id)).measurable
    simp only [Real.coe_toNNReal r hr] at h1
    exact h1.symm
  have hΦ0 : Φ 0 = g y := by
    simp [Φ, γ]
  have hΦ_cont : ContinuousOn Φ (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
    · intro ⟨r, _⟩
      exact (hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
    · intro ⟨r, _⟩
      exact ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact (hC _).1
    · refine ae_of_all _ fun w => ?_
      exact hg_cont.comp (continuous_const.add ((Real.continuous_sqrt.comp continuous_subtype_val).mul continuous_const))
  have hΨ_cont : ContinuousOn Ψ (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_const.mul (continuous_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_)
    · intro ⟨r, _⟩
      exact (hg''_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
    · intro ⟨r, _⟩
      exact ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact (hC _).2.2
    · refine ae_of_all _ fun w => ?_
      exact hg''_cont.comp (continuous_const.add ((Real.continuous_sqrt.comp continuous_subtype_val).mul continuous_const))
  have hγ_abs_int : Integrable (fun w : ℝ => |w|) γ := by
    have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) γ := ⟨aemeasurable_id, Measure.map_id⟩
    exact hlaw.hasGaussianLaw.integrable.norm
  have hΦ_deriv : ∀ r : ℝ, 0 < r → HasDerivAt Φ (Ψ r) r := by
    intro r hr
    let δ : ℝ := r / 2
    have hδ : 0 < δ := by positivity
    let F : ℝ → ℝ → ℝ := fun t w => g (y + Real.sqrt t * w)
    let F' : ℝ → ℝ → ℝ := fun t w => g' (y + Real.sqrt t * w) * (w / (2 * Real.sqrt t))
    have hdiff_F : ∀ w, ∀ t ∈ Metric.ball r δ, HasDerivAt (fun s => F s w) (F' t w) t := by
      intro w t ht
      have ht_pos : 0 < t := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
        dsimp only [δ] at ht; linarith
      have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht_pos.ne'
      have h2 : HasDerivAt (fun s => y + Real.sqrt s * w) ((1 / (2 * Real.sqrt t)) * w) t :=
        (h1.mul_const w).const_add y
      have h3 := (hg (y + Real.sqrt t * w)).comp t h2
      have heq : g' (y + Real.sqrt t * w) * (1 / (2 * Real.sqrt t) * w) = F' t w := by
        dsimp only [F']; ring
      rwa [heq] at h3
    have hdom_F' : ∀ᵐ w ∂γ, ∀ t ∈ Metric.ball r δ, ‖F' t w‖ ≤ (C / (2 * Real.sqrt δ)) * |w| := by
      refine ae_of_all _ fun w t ht => ?_
      have ht_ge : δ ≤ t := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; dsimp only [δ] at ht ⊢; linarith
      have hsq_le : Real.sqrt δ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht_ge
      have hsq_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (mul_pos two_pos (lt_of_lt_of_le hsq_pos hsq_le))]
      have hdiv_le : |w| / (2 * Real.sqrt t) ≤ |w| / (2 * Real.sqrt δ) :=
        div_le_div_of_nonneg_left (abs_nonneg w) (by positivity) (by linarith)
      calc |g' (y + Real.sqrt t * w)| * (|w| / (2 * Real.sqrt t))
          ≤ C * (|w| / (2 * Real.sqrt δ)) :=
            mul_le_mul (hC _).2.1 hdiv_le (by positivity) hC_nn
        _ = (C / (2 * Real.sqrt δ)) * |w| := by ring
    have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds r hδ)
      (Filter.Eventually.of_forall fun t =>
        (hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (Integrable.of_bound
        (hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable
        C (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact (hC _).1))
      ((hg'_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
        (continuous_id.div_const _)).aestronglyMeasurable
      hdom_F' (hγ_abs_int.const_mul _) (ae_of_all _ hdiff_F)
    have hstein_eq : (∫ w, F' r w ∂γ) = Ψ r := by
      have hsq_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
      have hpull : (∫ w, F' r w ∂γ) = (2 * Real.sqrt r)⁻¹ * ∫ w, w * g' (y + Real.sqrt r * w) ∂γ := by
        rw [← integral_const_mul]
        congr 1; funext w; dsimp only [F']; ring
      rw [hpull]
      have hderiv_w : ∀ w, HasDerivAt (fun x => g' (y + Real.sqrt r * x))
          (Real.sqrt r * g'' (y + Real.sqrt r * w)) w := by
        intro w
        have h1 : HasDerivAt (fun x => y + Real.sqrt r * x) (Real.sqrt r) w := by
          simpa using ((hasDerivAt_id w).const_mul (Real.sqrt r)).const_add y
        exact ((hg' (y + Real.sqrt r * w)).comp w h1).congr_deriv (by ring)
      have hstein := stein_gaussianReal hderiv_w
        (continuous_const.mul (hg''_cont.comp (continuous_const.add (continuous_const.mul continuous_id))))
        ⟨C, fun w => (hC _).2.1⟩
        ⟨Real.sqrt r * C, fun w => by
          rw [abs_mul, abs_of_pos hsq_pos]; exact mul_le_mul_of_nonneg_left (hC _).2.2 hsq_pos.le⟩
      rw [hstein, integral_const_mul, ← mul_assoc]
      have hcancel : (2 * Real.sqrt r)⁻¹ * Real.sqrt r = 1 / 2 := by field_simp [hsq_pos.ne']
      rw [hcancel]
    exact hstein_eq ▸ hmain.2
  rcases eq_or_lt_of_le (NNReal.coe_nonneg h) with hh0 | hh_pos
  · rw [← hΦ_eq h, ← hh0, hΦ0, sub_self, intervalIntegral.integral_same, mul_zero]
  · have hFTC_eps : ∀ ε : ℝ, 0 < ε → ε ≤ (h : ℝ) → Φ (h : ℝ) - Φ ε = ∫ r in ε..(h : ℝ), Ψ r := by
      intro ε hε hεh
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hΦ_deriv r (by rw [Set.uIcc_of_le hεh] at hr; linarith [hr.1]))
        ((hΨ_cont.mono (fun r hr => le_trans hε.le hr.1)).intervalIntegrable_of_Icc (μ := volume) hεh)
      exact h1.symm
    have hΨ_int : IntervalIntegrable Ψ volume 0 (h : ℝ) :=
      (hΨ_cont.mono (fun r hr => hr.1)).intervalIntegrable_of_Icc (μ := volume) hh_pos.le
    have hL_tend : Tendsto (fun ε : ℝ => Φ (h : ℝ) - Φ ε) (𝓝[>] 0) (𝓝 (Φ (h : ℝ) - Φ 0)) :=
      tendsto_const_nhds.sub ((hΦ_cont 0 Set.self_mem_Ici).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
    have hR_tend : Tendsto (fun ε : ℝ => ∫ r in ε..(h : ℝ), Ψ r) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..(h : ℝ), Ψ r)) := by
      have hprim := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (a := 0) (b := (h : ℝ))
        (by rw [Set.uIcc_of_le hh_pos.le]; exact (hΨ_cont.mono fun r hr => hr.1).integrableOn_Icc)
      have hc0 := hprim 0 (by rw [Set.uIcc_of_le hh_pos.le]; exact ⟨le_rfl, hh_pos.le⟩)
      have hsub : Set.Ioo (0 : ℝ) (h : ℝ) ⊆ Set.uIcc 0 (h : ℝ) := by
        rw [Set.uIcc_of_le hh_pos.le]; exact Set.Ioo_subset_Icc_self
      have hmem : Set.Ioo (0 : ℝ) (h : ℝ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hh_pos
      exact (hc0.mono_left (nhdsWithin_mono 0 (Set.Ioo_subset_Icc_self.trans (by rw [Set.uIcc_of_le hh_pos.le])))).mono_left
        (nhdsWithin_le_iff.mpr (by
          rw [mem_nhdsWithin]
          exact ⟨Set.Iio (h : ℝ), isOpen_Iio, hh_pos, fun r ⟨hr1, hr2⟩ => ⟨hr2, hr1⟩⟩))
    have hev : (fun ε : ℝ => Φ (h : ℝ) - Φ ε) =ᶠ[𝓝[>] 0] (fun ε : ℝ => ∫ r in ε..(h : ℝ), Ψ r) := by
      filter_upwards [Ioo_mem_nhdsGT hh_pos] with ε ⟨hε0, hεh⟩
      exact hFTC_eps ε hε0 hεh.le
    have hfinal : Φ (h : ℝ) - Φ 0 = ∫ r in (0 : ℝ)..(h : ℝ), Ψ r :=
      tendsto_nhds_unique (hL_tend.congr' hev) hR_tend
    rw [← hΦ_eq h, ← hΦ0, hfinal, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le hh_pos.le] at hr
    exact hΨ_eq r hr.1
lemma discrete_optional_stopping {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (h : ℝ≥0) (N : ℕ) {α β : Ω → ℕ} (hαβ : ∀ ω, α ω ≤ β ω) (hβN : ∀ ω, β ω ≤ N)
    (hα_st : ∀ k ≤ N, @MeasurableSet Ω (browFilt B (k * h)) {ω | α ω ≤ k})
    (hβ_st : ∀ k ≤ N, @MeasurableSet Ω (browFilt B (k * h)) {ω | β ω ≤ k})
    {E : Set Ω} (hE_st : ∀ k ≤ N, ∃ A : Set Ω,
      @MeasurableSet Ω (browFilt B (k * h)) A ∧ (E ∩ {ω | α ω ≤ k ∧ k < β ω} : Set Ω) =ᵐ[P] A) :
    (∫ ω in E, B ((β ω : ℝ≥0) * h) ω ∂P) = ∫ ω in E, B ((α ω : ℝ≥0) * h) ω ∂P := by
  have hint_grid : ∀ k : ℕ, Integrable (B ((k : ℝ≥0) * h)) P :=
    fun k => hB.toIsPreBrownianReal.integrable_eval _
  have htel : ∀ ω, B ((β ω : ℝ≥0) * h) ω - B ((α ω : ℝ≥0) * h) ω =
      ∑ k ∈ Finset.range N,
        Set.indicator {ω' | α ω' ≤ k ∧ k < β ω'}
          (fun ω' => B ((((k : ℝ≥0) * h) + h)) ω' - B ((k : ℝ≥0) * h) ω') ω := by
    intro ω
    have hsum : ∀ n : ℕ, α ω ≤ n →
        B ((n : ℝ≥0) * h) ω - B ((α ω : ℝ≥0) * h) ω =
          ∑ k ∈ Finset.range n,
            Set.indicator {ω' | α ω' ≤ k}
              (fun ω' => B (((k : ℝ≥0) * h) + h) ω' - B ((k : ℝ≥0) * h) ω') ω := by
      intro n hn
      induction n with
      | zero =>
          have hα0 : α ω = 0 := Nat.eq_zero_of_le_zero hn
          simp [hα0]
      | succ m ih =>
          rw [Finset.sum_range_succ]
          by_cases hαm : α ω ≤ m
          · have h1 := ih hαm
            have hmem : ω ∈ ({ω' | α ω' ≤ m} : Set Ω) := hαm
            rw [Set.indicator_of_mem hmem]
            have hcast : ((m + 1 : ℕ) : ℝ≥0) * h = (m : ℝ≥0) * h + h := by
              push_cast; ring
            rw [hcast]; linarith
          · have hα_eq : α ω = m + 1 := by omega
            have hnot : ω ∉ ({ω' | α ω' ≤ m} : Set Ω) := fun h1 => hαm h1
            rw [Set.indicator_of_notMem hnot, add_zero, hα_eq, sub_self]
            symm
            refine Finset.sum_eq_zero fun k hk => ?_
            have hk_lt : k < m := Finset.mem_range.mp hk
            exact Set.indicator_of_notMem (show ω ∉ ({ω' | α ω' ≤ k} : Set Ω) by show ¬ (α ω ≤ k); omega) _
    have h1 := hsum (β ω) (hαβ ω)
    rw [h1]
    have hsub : Finset.range (β ω) ⊆ Finset.range N := Finset.range_mono (hβN ω)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkβ : k < β ω := Finset.mem_range.mp hk
      by_cases hαk : α ω ≤ k
      · rw [Set.indicator_of_mem (show ω ∈ ({ω' | α ω' ≤ k} : Set Ω) from hαk),
          Set.indicator_of_mem (show ω ∈ ({ω' | α ω' ≤ k ∧ k < β ω'} : Set Ω) from ⟨hαk, hkβ⟩)]
      · rw [Set.indicator_of_notMem (show ω ∉ ({ω' | α ω' ≤ k} : Set Ω) from hαk),
          Set.indicator_of_notMem (show ω ∉ ({ω' | α ω' ≤ k ∧ k < β ω'} : Set Ω) from fun h => hαk h.1)]
    · intro k _ hnot
      have hge : ¬ (k < β ω) := fun h => hnot (Finset.mem_range.mpr h)
      exact Set.indicator_of_notMem (show ω ∉ ({ω' | α ω' ≤ k ∧ k < β ω'} : Set Ω) from fun h => hge h.2) _
  have hint_stop : ∀ (τ : Ω → ℕ), (∀ ω, τ ω ≤ N) →
      (∀ k ≤ N, MeasurableSet {ω | τ ω ≤ k}) → Integrable (fun ω => B ((τ ω : ℝ≥0) * h) ω) P := by
    intro τ hτN hτm
    have heq : (fun ω => B ((τ ω : ℝ≥0) * h) ω) =
        fun ω => ∑ k ∈ Finset.range (N + 1), Set.indicator {ω' | τ ω' = k} (B ((k : ℝ≥0) * h)) ω := by
      funext ω
      rw [Finset.sum_eq_single (τ ω)]
      · simp
      · intro k _ hk; exact Set.indicator_of_notMem (by show τ ω ≠ k; exact hk.symm) _
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hτN ω))) hnot
    rw [heq]
    refine integrable_finsetSum _ fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmeq : MeasurableSet {ω | τ ω = k} := by
      rcases k with _ | k
      · simpa [Nat.le_zero] using hτm 0 (Nat.zero_le N)
      · have hset : {ω | τ ω = k + 1} = {ω | τ ω ≤ k + 1} \ {ω | τ ω ≤ k} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
        rw [hset]
        exact (hτm (k + 1) hkN).diff (hτm k (Nat.le_of_succ_le hkN))
    exact (hint_grid k).indicator hmeq
  have hint_β := hint_stop β hβN (fun k hk => browFilt_le hB_meas _ _ (hβ_st k hk))
  have hint_α := hint_stop α (fun ω => le_trans (hαβ ω) (hβN ω))
    (fun k hk => browFilt_le hB_meas _ _ (hα_st k hk))
  suffices hzero : (∫ ω in E, (B ((β ω : ℝ≥0) * h) ω - B ((α ω : ℝ≥0) * h) ω) ∂P) = 0 by
    rw [integral_sub hint_β.integrableOn hint_α.integrableOn] at hzero
    linarith
  simp_rw [htel]
  have hint_term : ∀ k ∈ Finset.range N, IntegrableOn
      (Set.indicator {ω' | α ω' ≤ k ∧ k < β ω'}
        (fun ω' => B (((k : ℝ≥0) * h) + h) ω' - B ((k : ℝ≥0) * h) ω')) E P := by
    intro k hk
    have hkN : k ≤ N := le_of_lt (Finset.mem_range.mp hk)
    have hm1 : MeasurableSet {ω | α ω ≤ k} := browFilt_le hB_meas _ _ (hα_st k hkN)
    have hm2 : MeasurableSet {ω | k < β ω} := by
      have : {ω | k < β ω} = {ω | β ω ≤ k}ᶜ := by ext ω; simp
      rw [this]; exact (browFilt_le hB_meas _ _ (hβ_st k hkN)).compl
    exact (((hB.toIsPreBrownianReal.integrable_eval _).sub
      (hB.toIsPreBrownianReal.integrable_eval _)).indicator (hm1.inter hm2)).integrableOn
  rw [integral_finsetSum _ hint_term]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hkN : k ≤ N := le_of_lt (Finset.mem_range.mp hk)
  obtain ⟨Ak, hAk_meas, hAk_ae⟩ := hE_st k hkN
  have hm_ind : MeasurableSet {ω | α ω ≤ k ∧ k < β ω} := by
    have hm1 : MeasurableSet {ω | α ω ≤ k} := browFilt_le hB_meas _ _ (hα_st k hkN)
    have hm2 : MeasurableSet {ω | k < β ω} := by
      have : {ω | k < β ω} = {ω | β ω ≤ k}ᶜ := by ext ω; simp
      rw [this]; exact (browFilt_le hB_meas _ _ (hβ_st k hkN)).compl
    exact hm1.inter hm2
  rw [setIntegral_indicator hm_ind, setIntegral_congr_set hAk_ae]
  exact setIntegral_brownian_increment_eq_zero hB hB_meas ((k : ℝ≥0) * h) h hAk_meas
lemma discrete_submartingale_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (h : ℝ≥0) (N : ℕ) {τ : Ω → ℕ} (hτN : ∀ ω, τ ω ≤ N)
    (hτ_st : ∀ k ≤ N, @MeasurableSet Ω (browFilt B (k * h)) {ω | τ ω ≤ k})
    {E : Set Ω} (hE_st : ∀ k ≤ N, @MeasurableSet Ω (browFilt B (k * h)) (E ∩ {ω | τ ω ≤ k})) :
    (∫ ω in E, B ((τ ω : ℝ≥0) * h) ω ^ 2 ∂P) ≤ ∫ ω in E, B ((N : ℝ≥0) * h) ω ^ 2 ∂P := by
  have hint_sq : ∀ k : ℕ, Integrable (fun ω => B ((k : ℝ≥0) * h) ω ^ 2) P := fun k => by
    have hL2 := (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval ((k : ℝ≥0) * h)).memLp_two
    have : (fun ω => B ((k : ℝ≥0) * h) ω ^ 2) = fun ω => B ((k : ℝ≥0) * h) ω * B ((k : ℝ≥0) * h) ω := by
      funext ω; ring
    rw [this]; exact hL2.integrable_mul hL2
  have htel : ∀ ω, B ((N : ℝ≥0) * h) ω ^ 2 - B ((τ ω : ℝ≥0) * h) ω ^ 2 =
      ∑ k ∈ Finset.range N,
        Set.indicator {ω' | τ ω' ≤ k}
          (fun ω' => B (((k : ℝ≥0) * h) + h) ω' ^ 2 - B ((k : ℝ≥0) * h) ω' ^ 2) ω := by
    intro ω
    have hsum : ∀ n : ℕ, τ ω ≤ n →
        B ((n : ℝ≥0) * h) ω ^ 2 - B ((τ ω : ℝ≥0) * h) ω ^ 2 =
          ∑ k ∈ Finset.range n,
            Set.indicator {ω' | τ ω' ≤ k}
              (fun ω' => B (((k : ℝ≥0) * h) + h) ω' ^ 2 - B ((k : ℝ≥0) * h) ω' ^ 2) ω := by
      intro n hn
      induction n with
      | zero => have h0 : τ ω = 0 := Nat.eq_zero_of_le_zero hn; simp [h0]
      | succ m ih =>
          rw [Finset.sum_range_succ]
          by_cases hτm : τ ω ≤ m
          · have h1 := ih hτm
            rw [Set.indicator_of_mem (show ω ∈ ({ω' | τ ω' ≤ m} : Set Ω) from hτm)]
            have hcast : ((m + 1 : ℕ) : ℝ≥0) * h = (m : ℝ≥0) * h + h := by push_cast; ring
            rw [hcast]; linarith
          · have hτeq : τ ω = m + 1 := by omega
            rw [Set.indicator_of_notMem (show ω ∉ ({ω' | τ ω' ≤ m} : Set Ω) from hτm), add_zero, hτeq, sub_self]
            symm
            refine Finset.sum_eq_zero fun k hk => ?_
            have := Finset.mem_range.mp hk
            exact Set.indicator_of_notMem (show ω ∉ ({ω' | τ ω' ≤ k} : Set Ω) by show ¬ (τ ω ≤ k); omega) _
    exact hsum N (hτN ω)
  have hint_τ : Integrable (fun ω => B ((τ ω : ℝ≥0) * h) ω ^ 2) P := by
    have heq : (fun ω => B ((τ ω : ℝ≥0) * h) ω ^ 2) =
        fun ω => ∑ k ∈ Finset.range (N + 1), Set.indicator {ω' | τ ω' = k} (fun ω' => B ((k : ℝ≥0) * h) ω' ^ 2) ω := by
      funext ω
      rw [Finset.sum_eq_single (τ ω)]
      · simp
      · intro k _ hk; exact Set.indicator_of_notMem (by show τ ω ≠ k; exact hk.symm) _
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hτN ω))) hnot
    rw [heq]
    refine integrable_finsetSum _ fun k hk => ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmeq : MeasurableSet {ω | τ ω = k} := by
      rcases k with _ | k
      · simpa [Nat.le_zero] using browFilt_le hB_meas _ _ (hτ_st 0 (Nat.zero_le N))
      · have hset : {ω | τ ω = k + 1} = {ω | τ ω ≤ k + 1} \ {ω | τ ω ≤ k} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
        rw [hset]
        exact (browFilt_le hB_meas _ _ (hτ_st (k + 1) hkN)).diff
          (browFilt_le hB_meas _ _ (hτ_st k (Nat.le_of_succ_le hkN)))
    exact (hint_sq k).indicator hmeq
  suffices hnn : 0 ≤ ∫ ω in E, (B ((N : ℝ≥0) * h) ω ^ 2 - B ((τ ω : ℝ≥0) * h) ω ^ 2) ∂P by
    rw [integral_sub (hint_sq N).integrableOn hint_τ.integrableOn] at hnn
    linarith
  simp_rw [htel]
  have hint_term : ∀ k ∈ Finset.range N, IntegrableOn
      (Set.indicator {ω' | τ ω' ≤ k}
        (fun ω' => B (((k : ℝ≥0) * h) + h) ω' ^ 2 - B ((k : ℝ≥0) * h) ω' ^ 2)) E P := by
    intro k hk
    have hkN : k ≤ N := le_of_lt (Finset.mem_range.mp hk)
    have hmk : MeasurableSet {ω | τ ω ≤ k} := browFilt_le hB_meas _ _ (hτ_st k hkN)
    have hL2 := (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval (((k : ℝ≥0) * h) + h)).memLp_two
    have hint1 : Integrable (fun ω => B (((k : ℝ≥0) * h) + h) ω ^ 2) P := by
      have : (fun ω => B (((k : ℝ≥0) * h) + h) ω ^ 2) = fun ω => B (((k : ℝ≥0) * h) + h) ω * B (((k : ℝ≥0) * h) + h) ω := by
        funext ω; ring
      rw [this]; exact hL2.integrable_mul hL2
    exact ((hint1.sub (hint_sq k)).indicator hmk).integrableOn
  rw [integral_finsetSum _ hint_term]
  refine Finset.sum_nonneg fun k hk => ?_
  have hkN : k ≤ N := le_of_lt (Finset.mem_range.mp hk)
  have hmk : MeasurableSet {ω | τ ω ≤ k} := browFilt_le hB_meas _ _ (hτ_st k hkN)
  rw [setIntegral_indicator hmk, setIntegral_brownian_sq_increment hB hB_meas ((k : ℝ≥0) * h) h (hE_st k hkN)]
  exact mul_nonneg (NNReal.coe_nonneg h) ENNReal.toReal_nonneg
lemma integrable_sup_abs_B {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω)) (T : ℝ≥0) :
    Integrable (fun ω => ⨆ u : Set.Icc (0 : ℝ≥0) T, |B u.val ω|) P := by
  let M : ℕ → Ω → ℝ := fun m ω =>
    (Finset.range (2 ^ m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun k => |B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω|
  have hM_meas : ∀ m, Measurable (M m) := by
    intro m
    have hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty),
        Measurable (fun ω => s.sup' hs fun k => |B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω|) := by
      intro s hs
      refine Finset.Nonempty.cons_induction (fun a => (hB_meas _).abs) (fun a t ha ht ih => ?_) hs
      have hrew : (fun ω => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha)
            fun k => |B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω|) =
          fun ω => max |B (((a : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω|
            (t.sup' ht fun k => |B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω|) :=
        funext fun ω => Finset.sup'_cons ht _
      rw [hrew]
      exact (hB_meas _).abs.max ih
    exact hsup _ _
  have hM_nn : ∀ m ω, 0 ≤ M m ω := fun m ω =>
    le_trans (abs_nonneg (B (((0 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ m * T) ω))
      (Finset.le_sup' (s := Finset.range (2 ^ m + 1))
        (f := fun k => |B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω|)
        (b := 0) (Finset.mem_range.mpr (Nat.succ_pos _)))
  have hM_tail : ∀ m (n : ℕ), 0 < n →
      P {ω | (n : ℝ) ≤ M m ω} ≤ ENNReal.ofReal ((T : ℝ) / (n : ℝ) ^ 2) := by
    intro m n hn
    classical
    let h : ℝ≥0 := T / (2 : ℝ≥0) ^ m
    let N : ℕ := 2 ^ m
    have hgrid : ∀ k : ℕ, ((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T = (k : ℝ≥0) * h := fun k => by
      dsimp only [h]; ring
    let τ : Ω → ℕ := fun ω =>
      if hex : ∃ k ≤ N, (n : ℝ) ≤ |B ((k : ℝ≥0) * h) ω| then Nat.find hex else N
    have hτN : ∀ ω, τ ω ≤ N := by
      intro ω; dsimp only [τ]; split_ifs with hex
      · exact (Nat.find_spec hex).1
      · exact le_rfl
    have hτ_st : ∀ k ≤ N, @MeasurableSet Ω (browFilt B ((k : ℝ≥0) * h)) {ω | τ ω ≤ k} := by
      intro k hk
      by_cases hkN : k = N
      · subst hkN
        have : {ω | τ ω ≤ N} = Set.univ := Set.eq_univ_of_forall hτN
        rw [this]; exact MeasurableSet.univ
      · have hklt : k < N := lt_of_le_of_ne hk hkN
        have hset : {ω | τ ω ≤ k} = ⋃ j ∈ Finset.range (k + 1), {ω | (n : ℝ) ≤ |B ((j : ℝ≥0) * h) ω|} := by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
          constructor
          · intro hle
            dsimp only [τ] at hle
            split_ifs at hle with hex
            · exact ⟨Nat.find hex, Nat.lt_succ_of_le hle, (Nat.find_spec hex).2⟩
            · omega
          · rintro ⟨j, hj, hge⟩
            have hex : ∃ i ≤ N, (n : ℝ) ≤ |B ((i : ℝ≥0) * h) ω| := ⟨j, by omega, hge⟩
            simp only [τ, dif_pos hex]
            exact le_trans (Nat.find_min' hex ⟨by omega, hge⟩) (Nat.lt_succ_iff.mp hj)
        rw [hset]
        refine MeasurableSet.biUnion (Finset.countable_toSet _) fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hle_t : (j : ℝ≥0) * h ≤ (k : ℝ≥0) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjk) bot_le
        exact (continuous_abs.measurable.comp (measurable_browFilt_eval hle_t)) measurableSet_Ici
    let E : Set Ω := {ω | (n : ℝ) ≤ M m ω}
    have hE_eq : E = ⋃ j ∈ Finset.range (N + 1), {ω | (n : ℝ) ≤ |B ((j : ℝ≥0) * h) ω|} := by
      ext ω
      simp only [E, M, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      constructor
      · intro hge
        obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (2 ^ m + 1))
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
          (fun k => |B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω|)
        refine ⟨j, Finset.mem_range.mp hj, ?_⟩
        rw [← hgrid j, ← hjeq]; exact hge
      · rintro ⟨j, hj, hge⟩
        rw [← hgrid j] at hge
        exact le_trans hge (Finset.le_sup' (s := Finset.range (2 ^ m + 1))
          (f := fun k => |B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω|) (Finset.mem_range.mpr hj))
    have hE_st : ∀ k ≤ N, @MeasurableSet Ω (browFilt B ((k : ℝ≥0) * h)) (E ∩ {ω | τ ω ≤ k}) := by
      intro k hk
      by_cases hkN : k = N
      · subst hkN
        have : E ∩ {ω | τ ω ≤ N} = E := Set.inter_eq_left.mpr fun ω _ => hτN ω
        rw [this, hE_eq]
        refine MeasurableSet.biUnion (Finset.countable_toSet _) fun j hj => ?_
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hle_t : (j : ℝ≥0) * h ≤ (N : ℝ≥0) * h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjN) bot_le
        exact (continuous_abs.measurable.comp (measurable_browFilt_eval hle_t)) measurableSet_Ici
      · have hsub : {ω | τ ω ≤ k} ⊆ E := by
          intro ω hle
          simp only [Set.mem_ofPred_eq, τ] at hle
          split_ifs at hle with hex
          · rw [hE_eq]
            exact Set.mem_iUnion₂.mpr ⟨Nat.find hex, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_spec hex).1),
              (Nat.find_spec hex).2⟩
          · omega
        rw [Set.inter_eq_right.mpr hsub]
        exact hτ_st k hk
    have hsubm := discrete_submartingale_sq hB hB_meas h N hτN hτ_st hE_st
    have hlb : (n : ℝ) ^ 2 * P.real E ≤ ∫ ω in E, B ((τ ω : ℝ≥0) * h) ω ^ 2 ∂P := by
      have hconst : (n : ℝ) ^ 2 * P.real E = ∫ _ in E, (n : ℝ) ^ 2 ∂P := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      have hE_meas : MeasurableSet E := (measurableSet_le measurable_const (hM_meas m))
      have hint_τ : Integrable (fun ω => B ((τ ω : ℝ≥0) * h) ω ^ 2) P := by
        have hsq : ∀ k, Integrable (fun ω => B ((k : ℝ≥0) * h) ω ^ 2) P := fun k => by
          have hL2 := (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval ((k : ℝ≥0) * h)).memLp_two
          have : (fun ω => B ((k : ℝ≥0) * h) ω ^ 2) = fun ω => B ((k : ℝ≥0) * h) ω * B ((k : ℝ≥0) * h) ω := by
            funext ω; ring
          rw [this]; exact hL2.integrable_mul hL2
        have heq : (fun ω => B ((τ ω : ℝ≥0) * h) ω ^ 2) =
            fun ω => ∑ k ∈ Finset.range (N + 1), Set.indicator {ω' | τ ω' = k} (fun ω' => B ((k : ℝ≥0) * h) ω' ^ 2) ω := by
          funext ω
          rw [Finset.sum_eq_single (τ ω)]
          · simp
          · intro k _ hk; exact Set.indicator_of_notMem (by show τ ω ≠ k; exact hk.symm) _
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hτN ω))) hnot
        rw [heq]
        refine integrable_finsetSum _ fun k hk => ?_
        have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hmeq : MeasurableSet {ω | τ ω = k} := by
          rcases k with _ | k
          · simpa [Nat.le_zero] using browFilt_le hB_meas _ _ (hτ_st 0 (Nat.zero_le N))
          · have hset : {ω | τ ω = k + 1} = {ω | τ ω ≤ k + 1} \ {ω | τ ω ≤ k} := by
              ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
            rw [hset]
            exact (browFilt_le hB_meas _ _ (hτ_st (k + 1) hkN)).diff
              (browFilt_le hB_meas _ _ (hτ_st k (Nat.le_of_succ_le hkN)))
        exact (hsq k).indicator hmeq
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top P E)) hint_τ.integrableOn hE_meas fun ω hω => ?_
      rw [hE_eq] at hω
      rcases Set.mem_iUnion₂.mp hω with ⟨j, hj, hge⟩
      have hex : ∃ k ≤ N, (n : ℝ) ≤ |B ((k : ℝ≥0) * h) ω| := ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hge⟩
      have hspec : (n : ℝ) ≤ |B ((τ ω : ℝ≥0) * h) ω| := by simp only [τ, dif_pos hex]; exact (Nat.find_spec hex).2
      have hsq : (n : ℝ) ^ 2 ≤ |B ((τ ω : ℝ≥0) * h) ω| ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hspec 2
      rwa [sq_abs] at hsq
    have hNT : (N : ℝ≥0) * h = T := by
      dsimp only [N, h]; push_cast; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
    have hub : (∫ ω in E, B ((N : ℝ≥0) * h) ω ^ 2 ∂P) ≤ (T : ℝ) := by
      rw [hNT]
      have hL2 := (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval T).memLp_two
      have hintT : Integrable (fun ω => B T ω ^ 2) P := by
        have : (fun ω => B T ω ^ 2) = fun ω => B T ω * B T ω := by funext ω; ring
        rw [this]; exact hL2.integrable_mul hL2
      have hle := setIntegral_le_integral (s := E) hintT (ae_of_all _ fun _ => sq_nonneg _)
      have hvar := variance_fun_id_gaussianReal (μ := 0) (v := T)
      have hEqT : (∫ ω, B T ω ^ 2 ∂P) = (T : ℝ) := by
        have hlaw := hB.toIsPreBrownianReal.hasLaw_eval T
        have h1 : (∫ ω, B T ω ^ 2 ∂P) = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 T) := by
          rw [← hlaw.map_eq]
          exact (integral_map (hB_meas T).aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable).symm
        rw [h1]
        rw [variance_eq_integral (X := fun x : ℝ => x) aemeasurable_id] at hvar
        simpa [integral_id_gaussianReal] using hvar
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hPreal : P.real E ≤ (T : ℝ) / (n : ℝ) ^ 2 := (le_div_iff₀ hn_pos).mpr (by linarith)
    rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
    exact ENNReal.ofReal_le_ofReal hPreal
  have hM_lint_le : ∀ m, (∫⁻ ω, ENNReal.ofReal (M m ω) ∂P) ≤
      1 + ∑' n : ℕ, ENNReal.ofReal ((T : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    intro m
    have hpt : ∀ ω, ENNReal.ofReal (M m ω) ≤
        1 + ∑' n : ℕ, Set.indicator {ω' | ((n + 1 : ℕ) : ℝ) ≤ M m ω'} (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      let k : ℕ := ⌊M m ω⌋₊
      have hk_lt : M m ω < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle_k : ENNReal.ofReal (M m ω) ≤ 1 + (k : ℝ≥0∞) := by
        have : (1 : ℝ≥0∞) + (k : ℝ≥0∞) = ENNReal.ofReal ((k : ℝ) + 1) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one, add_comm]
        rw [this]
        exact ENNReal.ofReal_le_ofReal hk_lt.le
      have hsum_ge : (k : ℝ≥0∞) ≤ ∑' n : ℕ, Set.indicator {ω' | ((n + 1 : ℕ) : ℝ) ≤ M m ω'} (fun _ => (1 : ℝ≥0∞)) ω := by
        have hfin : (k : ℝ≥0∞) = ∑ n ∈ Finset.range k,
            Set.indicator {ω' | ((n + 1 : ℕ) : ℝ) ≤ M m ω'} (fun _ => (1 : ℝ≥0∞)) ω := by
          have h1 : ∀ n ∈ Finset.range k,
              Set.indicator {ω' | ((n + 1 : ℕ) : ℝ) ≤ M m ω'} (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
            intro n hn
            have hn_le : n + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hn)
            have hge : ((n + 1 : ℕ) : ℝ) ≤ M m ω :=
              le_trans (Nat.cast_le.mpr hn_le) (Nat.floor_le (hM_nn m ω))
            exact Set.indicator_of_mem (show ω ∈ ({ω' | ((n + 1 : ℕ) : ℝ) ≤ M m ω'} : Set Ω) from hge) _
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hfin]
        exact ENNReal.sum_le_tsum (Finset.range k)
      exact le_trans hle_k (add_le_add le_rfl hsum_ge)
    calc ∫⁻ ω, ENNReal.ofReal (M m ω) ∂P
        ≤ ∫⁻ ω, (1 + ∑' n : ℕ, Set.indicator {ω' | ((n + 1 : ℕ) : ℝ) ≤ M m ω'} (fun _ => (1 : ℝ≥0∞)) ω) ∂P :=
          lintegral_mono hpt
      _ = 1 + ∑' n : ℕ, P {ω' | ((n + 1 : ℕ) : ℝ) ≤ M m ω'} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_tsum fun n => (measurable_const.indicator
              (measurableSet_le measurable_const (hM_meas m))).aemeasurable]
          congr 1; refine tsum_congr fun n => ?_
          rw [lintegral_indicator_const (measurableSet_le measurable_const (hM_meas m)) 1, one_mul]
      _ ≤ 1 + ∑' n : ℕ, ENNReal.ofReal ((T : ℝ) / ((n : ℝ) + 1) ^ 2) := by
          gcongr with n
          simpa [Nat.cast_add, Nat.cast_one] using hM_tail m (n + 1) (Nat.succ_pos n)
  have hM_mono : ∀ m ω, M m ω ≤ M (m + 1) ω := by
    intro m ω
    refine Finset.sup'_le _ _ fun k hk => ?_
    have hk_le : k ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h2k : 2 * k ∈ Finset.range (2 ^ (m + 1) + 1) :=
      Finset.mem_range.mpr (by rw [pow_succ']; omega)
    have hdiv : ((2 * k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (m + 1) = (k : ℝ≥0) / (2 : ℝ≥0) ^ m := by
      push_cast; rw [pow_succ']; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
    have hle := Finset.le_sup' (s := Finset.range (2 ^ (m + 1) + 1))
      (f := fun j => |B (((j : ℝ≥0) / (2 : ℝ≥0) ^ (m + 1)) * T) ω|) h2k
    rw [hdiv] at hle
    exact hle
  let S : Ω → ℝ := fun ω => ⨆ u : Set.Icc (0 : ℝ≥0) T, |B u.val ω|
  have hS_eq : ∀ ω, S ω = ⨆ m : ℕ, M m ω := by
    intro ω
    have hbdd_u : BddAbove (Set.range fun u : Set.Icc (0 : ℝ≥0) T => |B u.val ω|) := by
      have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) T) := isCompact_Icc
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn ((hB_cont ω).abs.continuousOn)
      exact ⟨C, by rintro _ ⟨u, rfl⟩; simpa [Real.norm_eq_abs] using hC u.val u.property⟩
    have hM_le_S : ∀ m, M m ω ≤ S ω := by
      intro m
      refine Finset.sup'_le _ _ fun k hk => ?_
      have hk_le : k ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hu_mem : ((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T ∈ Set.Icc (0 : ℝ≥0) T := by
        refine ⟨bot_le, ?_⟩
        have hle1 : (k : ℝ≥0) / (2 : ℝ≥0) ^ m ≤ 1 :=
          (div_le_one (pow_pos two_pos m)).mpr (by exact_mod_cast hk_le)
        simpa using mul_le_mul_of_nonneg_right hle1 bot_le
      exact le_ciSup hbdd_u ⟨_, hu_mem⟩
    have hbdd_m : BddAbove (Set.range fun m : ℕ => M m ω) :=
      ⟨S ω, by rintro _ ⟨m, rfl⟩; exact hM_le_S m⟩
    have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
    apply le_antisymm
    · refine ciSup_le fun ⟨u, hu⟩ => ?_
      have hlim : ∃ k : ℕ → ℕ, (∀ m, k m ≤ 2 ^ m) ∧
          Tendsto (fun m => ((k m : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) atTop (𝓝 u) := by
        by_cases hT0 : T = 0
        · subst hT0
          have hu0 : u = 0 := le_antisymm hu.2 hu.1
          subst hu0; exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
        · have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hT0)
          let r : ℝ := (u : ℝ) / (T : ℝ)
          have hr0 : 0 ≤ r := div_nonneg (NNReal.coe_nonneg u) hTpos.le
          have hr1 : r ≤ 1 := (div_le_one hTpos).mpr (NNReal.coe_le_coe.mpr hu.2)
          refine ⟨fun m => ⌊(2 : ℝ) ^ m * r⌋₊, fun m => ?_, ?_⟩
          · have h1 : (2 : ℝ) ^ m * r ≤ (2 : ℝ) ^ m := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
            exact Nat.floor_le_of_le (by exact_mod_cast h1)
          · rw [← NNReal.tendsto_coe]
            have hreal : Tendsto (fun m : ℕ => ((⌊(2 : ℝ) ^ m * r⌋₊ : ℝ) / (2 : ℝ) ^ m) * (T : ℝ))
                atTop (𝓝 (r * (T : ℝ))) := by
              refine Tendsto.mul_const (T : ℝ) ?_
              rw [Metric.tendsto_atTop]
              intro ε hε
              obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
                (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) ε hε
              refine ⟨N, fun m hm => ?_⟩
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
              have hfl1 := Nat.floor_le (mul_nonneg h2pos.le hr0)
              have hfl2 := Nat.lt_floor_add_one ((2 : ℝ) ^ m * r)
              have hd : |(⌊(2 : ℝ) ^ m * r⌋₊ : ℝ) / (2 : ℝ) ^ m - r| ≤ (1 / 2 : ℝ) ^ m := by
                rw [abs_le]
                have h1 : (⌊(2 : ℝ) ^ m * r⌋₊ : ℝ) / (2 : ℝ) ^ m ≤ r := (div_le_iff₀ h2pos).mpr (by linarith)
                have h2 : r - (1 / 2 : ℝ) ^ m < (⌊(2 : ℝ) ^ m * r⌋₊ : ℝ) / (2 : ℝ) ^ m := by
                  rw [lt_div_iff₀ h2pos, sub_mul, one_div, inv_pow, inv_mul_cancel₀ h2pos.ne']; linarith
                exact ⟨by linarith, by linarith⟩
              have hN' := hN m hm
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
              rw [Real.dist_eq]; exact lt_of_le_of_lt hd hN'
            have hrT : r * (T : ℝ) = (u : ℝ) := div_mul_cancel₀ _ hTpos.ne'
            rw [hrT] at hreal
            simpa using hreal
      obtain ⟨k, hk_le, hk_tend⟩ := hlim
      have hcont_t := ((hB_cont ω).abs.tendsto u).comp hk_tend
      have hle_ev : ∀ m, |B (((k m : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω| ≤ ⨆ m' : ℕ, M m' ω := fun m =>
        le_trans (Finset.le_sup' (s := Finset.range (2 ^ m + 1))
          (f := fun j => |B (((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * T) ω|)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le m)))) (le_ciSup hbdd_m m)
      exact le_of_tendsto hcont_t (Filter.Eventually.of_forall hle_ev)
    · exact ciSup_le hM_le_S
  have hS_meas : Measurable S := by
    have : S = fun ω => ⨆ m : ℕ, M m ω := funext hS_eq
    rw [this]
    exact Measurable.iSup hM_meas
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω => by
    rw [hS_eq ω]
    have hbdd_m : BddAbove (Set.range fun m : ℕ => M m ω) := by
      have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) T) := isCompact_Icc
      obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn ((hB_cont ω).abs.continuousOn)
      refine ⟨C, ?_⟩
      rintro _ ⟨m, rfl⟩
      refine Finset.sup'_le _ _ fun k hk => ?_
      have hk_le : k ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hle1 : (k : ℝ≥0) / (2 : ℝ≥0) ^ m ≤ 1 :=
        (div_le_one (pow_pos two_pos m)).mpr (by exact_mod_cast hk_le)
      have hu_mem : ((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * T ∈ Set.Icc (0 : ℝ≥0) T :=
        ⟨bot_le, by simpa using mul_le_mul_of_nonneg_right hle1 bot_le⟩
      simpa [Real.norm_eq_abs] using hC _ hu_mem
    exact le_trans (hM_nn 0 ω) (le_ciSup hbdd_m 0)
  have hS_lint_lt : (∫⁻ ω, ENNReal.ofReal (S ω) ∂P) < ∞ := by
    have heq_ofReal : ∀ ω, ENNReal.ofReal (S ω) = ⨆ m : ℕ, ENNReal.ofReal (M m ω) := by
      intro ω
      rw [hS_eq ω]
      have hbdd_m : BddAbove (Set.range fun m : ℕ => M m ω) := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hB_cont ω).abs.continuousOn)
        refine ⟨C, ?_⟩; rintro _ ⟨m, rfl⟩
        refine Finset.sup'_le _ _ fun k hk => ?_
        have hle1 : (k : ℝ≥0) / (2 : ℝ≥0) ^ m ≤ 1 :=
          (div_le_one (pow_pos two_pos m)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        simpa [Real.norm_eq_abs] using hC _ ⟨bot_le, by simpa using mul_le_mul_of_nonneg_right hle1 bot_le⟩
      apply le_antisymm
      · have htend_m : Tendsto (fun m => M m ω) atTop (𝓝 (⨆ m, M m ω)) :=
          tendsto_atTop_ciSup (monotone_nat_of_le_succ fun m => hM_mono m ω) hbdd_m
        have htend_e : Tendsto (fun m => ENNReal.ofReal (M m ω)) atTop (𝓝 (ENNReal.ofReal (⨆ m, M m ω))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp htend_m
        exact le_of_tendsto htend_e
          (Filter.Eventually.of_forall fun m => le_iSup (fun m' => ENNReal.ofReal (M m' ω)) m)
      · exact iSup_le fun m => ENNReal.ofReal_le_ofReal (le_ciSup hbdd_m m)
    have hlint_eq : (∫⁻ ω, ENNReal.ofReal (S ω) ∂P) = ⨆ m : ℕ, ∫⁻ ω, ENNReal.ofReal (M m ω) ∂P := by
      simp_rw [heq_ofReal]
      exact lintegral_iSup (fun m => ENNReal.measurable_ofReal.comp (hM_meas m))
        (monotone_nat_of_le_succ fun m ω => ENNReal.ofReal_le_ofReal (hM_mono m ω))
    rw [hlint_eq]
    have hsum_lt : (1 : ℝ≥0∞) + ∑' n : ℕ, ENNReal.ofReal ((T : ℝ) / ((n : ℝ) + 1) ^ 2) < ∞ := by
      refine ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ?_⟩
      have hsumm : Summable (fun n : ℕ => (T : ℝ) / ((n : ℝ) + 1) ^ 2) := by
        have h1 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
          have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < (2 : ℕ))
          simp only [one_div]; exact h
        have h2 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
          have := (summable_nat_add_iff 1).mpr h1
          simp only [Nat.cast_add, Nat.cast_one] at this
          exact this
        have h3 := h2.mul_left (T : ℝ)
        refine h3.congr fun n => ?_; ring
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsumm]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (iSup_le hM_lint_le) hsum_lt
  refine ⟨hS_meas.aestronglyMeasurable, ?_⟩
  change HasFiniteIntegral S P
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hS_nn)]
  exact hS_lint_lt
lemma brownian_optional_stopping {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (T : ℝ≥0) {α β : Ω → ℝ≥0} (hαβ : ∀ ω, α ω ≤ β ω) (hβT : ∀ ω, β ω ≤ T)
    (hα_st : ∀ u : ℝ≥0, @MeasurableSet Ω (browFilt B u) {ω | α ω ≤ u})
    (hβ_st : ∀ u : ℝ≥0, @MeasurableSet Ω (browFilt B u) {ω | β ω ≤ u})
    {E : Set Ω}
    (hE_st : ∀ u : ℝ≥0, ∃ A : Set Ω,
      @MeasurableSet Ω (browFilt B u) A ∧
        (E ∩ {ω | α ω ≤ u} ∩ ({ω | β ω ≤ u} : Set Ω)ᶜ : Set Ω) =ᵐ[P] A) :
    (∫ ω in E, B (β ω) ω ∂P) = ∫ ω in E, B (α ω) ω ∂P := by
  classical
  by_cases hT0 : T = 0
  · subst hT0
    have heq : ∀ ω, B (β ω) ω = B (α ω) ω := fun ω => by
      have hβ0 : β ω = 0 := le_antisymm (hβT ω) bot_le
      have hα0 : α ω = 0 := le_antisymm (le_trans (hαβ ω) (hβT ω)) bot_le
      rw [hβ0, hα0]
    simp_rw [heq]
  have hTpos : (0 : ℝ≥0) < T := pos_of_ne_zero hT0
  let N : ℕ → ℕ := fun m => 2 ^ m
  let h : ℕ → ℝ≥0 := fun m => T / (2 : ℝ≥0) ^ m
  have hNT : ∀ m, (N m : ℝ≥0) * h m = T := fun m => by
    dsimp only [N, h]; push_cast
    field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
  let roundUp : ∀ (τ : Ω → ℝ≥0), (∀ ω, τ ω ≤ T) → ℕ → Ω → ℕ :=
    fun τ hτT m ω => Nat.find (⟨N m, by simpa [hNT m] using hτT ω⟩ : ∃ k : ℕ, τ ω ≤ (k : ℝ≥0) * h m)
  have hru_le_iff : ∀ (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) m ω k,
      roundUp τ hτT m ω ≤ k ↔ τ ω ≤ (k : ℝ≥0) * h m := fun τ hτT m ω k => by
    constructor
    · intro hle
      exact le_trans (Nat.find_spec (⟨N m, by simpa [hNT m] using hτT ω⟩ : ∃ j : ℕ, τ ω ≤ (j : ℝ≥0) * h m))
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) bot_le)
    · intro hle
      exact Nat.find_min' _ hle
  have hru_le_N : ∀ (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) m ω, roundUp τ hτT m ω ≤ N m :=
    fun τ hτT m ω => (hru_le_iff τ hτT m ω (N m)).mpr (by simpa [hNT m] using hτT ω)
  have hru_tend : ∀ (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T) ω,
      Tendsto (fun m => (roundUp τ hτT m ω : ℝ≥0) * h m) atTop (𝓝 (τ ω)) := by
    intro τ hτT ω
    rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
    intro ε hε
    have hgeom : Tendsto (fun m : ℕ => (T : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (T : ℝ)
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
    refine ⟨M0, fun m hm => ?_⟩
    have hlow : τ ω ≤ (roundUp τ hτT m ω : ℝ≥0) * h m :=
      (hru_le_iff τ hτT m ω (roundUp τ hτT m ω)).mp le_rfl
    have hup : (roundUp τ hτT m ω : ℝ≥0) * h m ≤ τ ω + h m := by
      cases hk : roundUp τ hτT m ω with
      | zero => simp
      | succ j =>
          have hnot : ¬ (τ ω ≤ (j : ℝ≥0) * h m) := by
            rw [← hru_le_iff τ hτT m ω j, hk]; omega
          have hlt : (j : ℝ≥0) * h m < τ ω := lt_of_not_ge hnot
          have hcast : ((j + 1 : ℕ) : ℝ≥0) * h m = (j : ℝ≥0) * h m + h m := by push_cast; ring
          rw [hcast]; exact add_le_add hlt.le le_rfl
    have hdist_le : |(((roundUp τ hτT m ω : ℝ≥0) * h m : ℝ≥0) : ℝ) - (τ ω : ℝ)| ≤ (h m : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlow))]
      have hup' : (((roundUp τ hτT m ω : ℝ≥0) * h m : ℝ≥0) : ℝ) ≤ (τ ω : ℝ) + (h m : ℝ) := by
        exact_mod_cast hup
      linarith
    have hh_eq : (h m : ℝ) = (T : ℝ) * (1 / 2 : ℝ) ^ m := by
      dsimp only [h]; push_cast; rw [one_div, inv_pow, div_eq_mul_inv]
    have hM' := hM0 m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM'
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hh_eq ▸ hdist_le) hM'
  let S : Ω → ℝ := fun ω => ⨆ u : Set.Icc (0 : ℝ≥0) T, |B u.val ω|
  have hS_int : Integrable S (P.restrict E) :=
    (integrable_sup_abs_B hB hB_meas hB_cont T).integrableOn
  have hlim_int : ∀ (τ : Ω → ℝ≥0) (hτT : ∀ ω, τ ω ≤ T)
      (hτ_st : ∀ u : ℝ≥0, @MeasurableSet Ω (browFilt B u) {ω | τ ω ≤ u}),
      Tendsto (fun m => ∫ ω in E, B ((roundUp τ hτT m ω : ℝ≥0) * h m) ω ∂P) atTop
        (𝓝 (∫ ω in E, B (τ ω) ω ∂P)) := by
    intro τ hτT hτ_st
    refine tendsto_integral_of_dominated_convergence S ?_ hS_int ?_ ?_
    · intro m
      have hmeas_m : Measurable (fun ω => B ((roundUp τ hτT m ω : ℝ≥0) * h m) ω) := by
        have heq : (fun ω => B ((roundUp τ hτT m ω : ℝ≥0) * h m) ω) =
            fun ω => ∑ k ∈ Finset.range (N m + 1),
              Set.indicator {ω' | roundUp τ hτT m ω' = k} (B ((k : ℝ≥0) * h m)) ω := by
          funext ω
          rw [Finset.sum_eq_single (roundUp τ hτT m ω)]
          · simp
          · intro k _ hk; exact Set.indicator_of_notMem (by show roundUp τ hτT m ω ≠ k; exact hk.symm) _
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hru_le_N τ hτT m ω))) hnot
        rw [heq]
        refine Finset.measurable_sum _ fun k hk => ?_
        have hmeq : MeasurableSet {ω | roundUp τ hτT m ω = k} := by
          rcases k with _ | k
          · have : {ω | roundUp τ hτT m ω = 0} = {ω | τ ω ≤ (0 : ℝ≥0) * h m} := by
              ext ω; simp [← Nat.le_zero, hru_le_iff]
            rw [this]; exact browFilt_le hB_meas _ _ (hτ_st _)
          · have : {ω | roundUp τ hτT m ω = k + 1} =
                {ω | τ ω ≤ ((k + 1 : ℕ) : ℝ≥0) * h m} \ {ω | τ ω ≤ (k : ℝ≥0) * h m} := by
              ext ω
              change roundUp τ hτT m ω = k + 1 ↔
                τ ω ≤ ((k + 1 : ℕ) : ℝ≥0) * h m ∧ ¬ (τ ω ≤ (k : ℝ≥0) * h m)
              rw [← hru_le_iff τ hτT m ω (k + 1), ← hru_le_iff τ hτT m ω k]
              omega
            rw [this]
            exact (browFilt_le hB_meas _ _ (hτ_st _)).diff (browFilt_le hB_meas _ _ (hτ_st _))
        exact (hB_meas _).indicator hmeq
      exact hmeas_m.aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun ω => ?_
      have hmem : (roundUp τ hτT m ω : ℝ≥0) * h m ∈ Set.Icc (0 : ℝ≥0) T := by
        refine ⟨bot_le, ?_⟩
        calc (roundUp τ hτT m ω : ℝ≥0) * h m
            ≤ (N m : ℝ≥0) * h m := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hru_le_N τ hτT m ω)) bot_le
          _ = T := hNT m
      have hbdd : BddAbove (Set.range fun u : Set.Icc (0 : ℝ≥0) T => |B u.val ω|) := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hB_cont ω).abs.continuousOn)
        exact ⟨C, by rintro _ ⟨u, rfl⟩; simpa [Real.norm_eq_abs] using hC u.val u.property⟩
      simpa [Real.norm_eq_abs, S] using le_ciSup hbdd ⟨_, hmem⟩
    · refine ae_of_all _ fun ω => ((hB_cont ω).tendsto (τ ω)).comp (hru_tend τ hτT ω)
  have hαT : ∀ ω, α ω ≤ T := fun ω => le_trans (hαβ ω) (hβT ω)
  have hEq_m : ∀ m, (∫ ω in E, B ((roundUp β hβT m ω : ℝ≥0) * h m) ω ∂P) =
      ∫ ω in E, B ((roundUp α hαT m ω : ℝ≥0) * h m) ω ∂P := by
    intro m
    refine discrete_optional_stopping hB hB_meas (h m) (N m)
      (fun ω => (hru_le_iff α hαT m ω _).mpr (le_trans (hαβ ω)
        ((hru_le_iff β hβT m ω _).mp le_rfl)))
      (hru_le_N β hβT m)
      (fun k _ => by
        have : {ω | roundUp α hαT m ω ≤ k} = {ω | α ω ≤ (k : ℝ≥0) * h m} := by
          ext ω; exact hru_le_iff α hαT m ω k
        rw [this]; exact hα_st _)
      (fun k _ => by
        have : {ω | roundUp β hβT m ω ≤ k} = {ω | β ω ≤ (k : ℝ≥0) * h m} := by
          ext ω; exact hru_le_iff β hβT m ω k
        rw [this]; exact hβ_st _)
      (fun k _ => by
        have : (E ∩ {ω | roundUp α hαT m ω ≤ k ∧ k < roundUp β hβT m ω} : Set Ω) =
            (E ∩ {ω | α ω ≤ (k : ℝ≥0) * h m} ∩ ({ω | β ω ≤ (k : ℝ≥0) * h m} : Set Ω)ᶜ : Set Ω) := by
          ext ω; simp [hru_le_iff, ← not_le, and_assoc]
        rw [this]; exact hE_st _)
  have hlim_β := hlim_int β hβT hβ_st
  have hlim_α := hlim_int α hαT hα_st
  simp_rw [hEq_m] at hlim_β
  exact tendsto_nhds_unique hlim_β hlim_α
lemma integrable_B_stopped {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (T : ℝ≥0) {τ : Ω → ℝ≥0} (hτ_meas : Measurable τ) (hτT : ∀ ω, τ ω ≤ T) :
    Integrable (fun ω => B (τ ω) ω) P := by
  have hS := integrable_sup_abs_B hB hB_meas hB_cont T
  have hm : Measurable (fun ω => B (τ ω) ω) := by
    simpa [Function.comp_def, Real.toNNReal_coe] using
      (measurable_B_uncurry hB_meas hB_cont).comp
        ((NNReal.continuous_coe.measurable.comp hτ_meas).prodMk measurable_id)
  refine hS.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have hbdd : BddAbove (Set.range fun u : Set.Icc (0 : ℝ≥0) T => |B u.val ω|) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hB_cont ω).abs.continuousOn)
    exact ⟨C, by rintro _ ⟨u, rfl⟩; simpa [Real.norm_eq_abs] using hC u.val u.property⟩
  simpa [Real.norm_eq_abs] using le_ciSup hbdd ⟨τ ω, bot_le, hτT ω⟩
end
end M3
namespace M4
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open OMA.S_mo_228950
open M3
noncomputable section
def exitTime {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x a b : ℝ) (ω : Ω) : ℝ≥0∞ :=
  sInf {u : ℝ≥0∞ | ∃ r : ℝ≥0, u = (r : ℝ≥0∞) ∧ (x + B r ω ≤ a ∨ b ≤ x + B r ω)}
def stoppedExit {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x a b : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (t : ℝ≥0∞) (exitTime B x a b ω)).toNNReal
lemma coe_stoppedExit {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x a b : ℝ) (t : ℝ≥0) (ω : Ω) :
    (stoppedExit B x a b t ω : ℝ≥0∞) = min (t : ℝ≥0∞) (exitTime B x a b ω) :=
  ENNReal.coe_toNNReal (lt_of_le_of_lt (min_le_left _ _) ENNReal.coe_lt_top).ne
lemma stoppedExit_le {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (x a b : ℝ) (t : ℝ≥0) (ω : Ω) :
    stoppedExit B x a b t ω ≤ t := by
  rw [← ENNReal.coe_le_coe, coe_stoppedExit]
  exact min_le_left _ _
lemma exitTime_le_iff {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) (x a b : ℝ) (u : ℝ≥0) (ω : Ω) :
    exitTime B x a b ω ≤ (u : ℝ≥0∞) ↔
      ∃ r ∈ Set.Icc (0 : ℝ≥0) u, x + B r ω ≤ a ∨ b ≤ x + B r ω := by
  constructor
  · intro hle
    let S : Set ℝ≥0 := {r : ℝ≥0 | x + B r ω ≤ a ∨ b ≤ x + B r ω}
    have hS_ne : S.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have hempty : {v : ℝ≥0∞ | ∃ r : ℝ≥0, v = (r : ℝ≥0∞) ∧ (x + B r ω ≤ a ∨ b ≤ x + B r ω)} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro r _ hmem
        have : r ∈ S := hmem
        rw [hne] at this; exact this
      have htop : exitTime B x a b ω = ∞ := by rw [exitTime, hempty, sInf_empty]
      rw [htop] at hle
      exact (ENNReal.coe_lt_top.not_ge hle)
    have hS_closed : IsClosed S := by
      have hc : Continuous (fun r : ℝ≥0 => x + B r ω) := continuous_const.add (hB_cont ω)
      exact (isClosed_le hc continuous_const).union (isClosed_le continuous_const hc)
    let r₀ : ℝ≥0 := sInf S
    have hr₀_mem : r₀ ∈ S := hS_closed.csInf_mem hS_ne (OrderBot.bddBelow S)
    have hr₀_le : (r₀ : ℝ≥0∞) ≤ (u : ℝ≥0∞) := by
      have hEq : exitTime B x a b ω = (r₀ : ℝ≥0∞) := by
        apply le_antisymm
        · exact sInf_le ⟨r₀, rfl, hr₀_mem⟩
        · refine le_sInf ?_
          rintro _ ⟨r, rfl, hr⟩
          exact ENNReal.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S) hr)
      rwa [← hEq]
    exact ⟨r₀, ⟨bot_le, ENNReal.coe_le_coe.mp hr₀_le⟩, hr₀_mem⟩
  · rintro ⟨r, ⟨_, hru⟩, hmem⟩
    exact le_trans (sInf_le ⟨r, rfl, hmem⟩) (ENNReal.coe_le_coe.mpr hru)
lemma exitTime_mem_of_lt_top {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) {x a b : ℝ} {ω : Ω}
    (hfin : exitTime B x a b ω < ∞) :
    x + B (exitTime B x a b ω).toNNReal ω ≤ a ∨ b ≤ x + B (exitTime B x a b ω).toNNReal ω := by
  let S : Set ℝ≥0 := {r : ℝ≥0 | x + B r ω ≤ a ∨ b ≤ x + B r ω}
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hempty : {v : ℝ≥0∞ | ∃ r : ℝ≥0, v = (r : ℝ≥0∞) ∧ (x + B r ω ≤ a ∨ b ≤ x + B r ω)} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro r _ hmem; have : r ∈ S := hmem; rw [hne] at this; exact this
    have htop : exitTime B x a b ω = ∞ := by rw [exitTime, hempty, sInf_empty]
    rw [htop] at hfin; exact lt_irrefl ∞ hfin
  have hS_closed : IsClosed S := by
    have hc : Continuous (fun r : ℝ≥0 => x + B r ω) := continuous_const.add (hB_cont ω)
    exact (isClosed_le hc continuous_const).union (isClosed_le continuous_const hc)
  have hr₀_mem : sInf S ∈ S := hS_closed.csInf_mem hS_ne (OrderBot.bddBelow S)
  have hEq : exitTime B x a b ω = ((sInf S : ℝ≥0) : ℝ≥0∞) := by
    apply le_antisymm
    · exact sInf_le ⟨sInf S, rfl, hr₀_mem⟩
    · refine le_sInf ?_
      rintro _ ⟨r, rfl, hr⟩
      exact ENNReal.coe_le_coe.mpr (csInf_le (OrderBot.bddBelow S) hr)
  rw [hEq, ENNReal.toNNReal_coe]
  exact hr₀_mem
lemma exitTime_inside_of_lt {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {x a b : ℝ} {ω : Ω} {r : ℝ≥0}
    (hlt : (r : ℝ≥0∞) < exitTime B x a b ω) :
    a < x + B r ω ∧ x + B r ω < b := by
  by_contra hnot
  push Not at hnot
  have hmem : x + B r ω ≤ a ∨ b ≤ x + B r ω := by
    by_cases ha : x + B r ω ≤ a
    · exact Or.inl ha
    · exact Or.inr (hnot (lt_of_not_ge ha))
  exact (not_le_of_gt hlt) (sInf_le ⟨r, rfl, hmem⟩)
lemma exitTime_Icc_of_le {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) {x a b : ℝ} {ω : Ω}
    (h0 : a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b) {r : ℝ≥0} (hle : (r : ℝ≥0∞) ≤ exitTime B x a b ω) :
    a ≤ x + B r ω ∧ x + B r ω ≤ b := by
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ r) with rfl | hr_pos
  · exact h0
  · let seq : ℕ → ℝ≥0 := fun n => r * (((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2))
    have htend : Tendsto seq atTop (𝓝 r) := by
      rw [← NNReal.tendsto_coe]
      have hreal : Tendsto (fun n : ℕ => (r : ℝ) * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 ((r : ℝ) * (1 - 0))) := by
        refine tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_)
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := h1.comp (tendsto_add_atTop_nat 1)
        refine h2.congr fun n => ?_; dsimp only [Function.comp_apply]; push_cast; ring
      have heq : (fun n : ℕ => (seq n : ℝ)) = fun n : ℕ => (r : ℝ) * (1 - 1 / ((n : ℝ) + 2)) := by
        funext n; dsimp only [seq]; push_cast
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        field_simp [hpos.ne']; ring
      rw [heq]; simpa [sub_zero, mul_one] using hreal
    have hlt_n : ∀ n : ℕ, (seq n : ℝ≥0∞) < exitTime B x a b ω := by
      intro n
      refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr ?_) hle
      have hlt1 : ((n : ℝ≥0) + 1) / ((n : ℝ≥0) + 2) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ≥0) < (n : ℝ≥0) + 2)]
        rw [← NNReal.coe_lt_coe]; push_cast; linarith
      simpa [seq] using mul_lt_mul_of_pos_left hlt1 hr_pos
    have hmem_n : ∀ n : ℕ, x + B (seq n) ω ∈ Set.Icc a b := fun n =>
      let ⟨h1, h2⟩ := exitTime_inside_of_lt (hlt_n n)
      ⟨h1.le, h2.le⟩
    have hlim : Tendsto (fun n => x + B (seq n) ω) atTop (𝓝 (x + B r ω)) :=
      ((continuous_const.add (hB_cont ω)).tendsto r).comp htend
    exact isClosed_Icc.mem_of_tendsto hlim (Filter.Eventually.of_forall hmem_n)
lemma exitTime_boundary_of_lt_top {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) {x a b : ℝ} {ω : Ω}
    (h0 : a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b) (hfin : exitTime B x a b ω < ∞) :
    x + B (exitTime B x a b ω).toNNReal ω = a ∨ x + B (exitTime B x a b ω).toNNReal ω = b := by
  have hIcc := exitTime_Icc_of_le hB_cont h0 (by rw [ENNReal.coe_toNNReal hfin.ne])
  rcases exitTime_mem_of_lt_top hB_cont hfin with ha | hb
  · exact Or.inl (le_antisymm ha hIcc.1)
  · exact Or.inr (le_antisymm hIcc.2 hb)
private lemma measurableSet_exitTime_le_aux {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (x a b : ℝ) (u : ℝ≥0) (hB_meas : ∀ r ≤ u, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) :
    MeasurableSet {ω | exitTime B x a b ω ≤ (u : ℝ≥0∞)} := by
  let hiM : ℕ → Ω → ℝ := fun m ω =>
    (Finset.range (2 ^ m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun k => x + B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω
  let loM : ℕ → Ω → ℝ := fun m ω =>
    (Finset.range (2 ^ m + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun k => x + B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω
  have hgrid_le : ∀ (m k : ℕ), k ≤ 2 ^ m → ((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * u ≤ u := fun m k hk => by
    have h1 : (k : ℝ≥0) / (2 : ℝ≥0) ^ m ≤ 1 :=
      (div_le_one (pow_pos two_pos m)).mpr (by exact_mod_cast hk)
    simpa using mul_le_mul_of_nonneg_right h1 bot_le
  have hhi_meas : ∀ m, Measurable (hiM m) := fun m => by
    have hsup : ∀ (s : Finset ℕ) (hs : s.Nonempty), (∀ k ∈ s, k ≤ 2 ^ m) →
        Measurable (fun ω => s.sup' hs fun k => x + B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω) := by
      intro s hs hle
      refine Finset.Nonempty.cons_induction
        (fun a ha => measurable_const.add (hB_meas _ (hgrid_le m a (ha a (Finset.mem_singleton_self a)))))
        (fun a t ha ht ih hle' => ?_) hs hle
      have ha_le : a ≤ 2 ^ m := hle' a (Finset.mem_cons_self a t)
      have ht_le : ∀ k ∈ t, k ≤ 2 ^ m := fun k hk => hle' k (Finset.mem_cons.mpr (Or.inr hk))
      have hrew : (fun ω => (Finset.cons a t ha).sup' (Finset.cons_nonempty ha)
            fun k => x + B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω) =
          fun ω => max (x + B (((a : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω)
            (t.sup' ht fun k => x + B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω) :=
        funext fun ω => Finset.sup'_cons ht _
      rw [hrew]
      exact (measurable_const.add (hB_meas _ (hgrid_le m a ha_le))).max (ih ht_le)
    exact hsup _ _ (fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hlo_meas : ∀ m, Measurable (loM m) := fun m => by
    have hinf : ∀ (s : Finset ℕ) (hs : s.Nonempty), (∀ k ∈ s, k ≤ 2 ^ m) →
        Measurable (fun ω => s.inf' hs fun k => x + B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω) := by
      intro s hs hle
      refine Finset.Nonempty.cons_induction
        (fun a ha => measurable_const.add (hB_meas _ (hgrid_le m a (ha a (Finset.mem_singleton_self a)))))
        (fun a t ha ht ih hle' => ?_) hs hle
      have ha_le : a ≤ 2 ^ m := hle' a (Finset.mem_cons_self a t)
      have ht_le : ∀ k ∈ t, k ≤ 2 ^ m := fun k hk => hle' k (Finset.mem_cons.mpr (Or.inr hk))
      have hrew : (fun ω => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha)
            fun k => x + B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω) =
          fun ω => min (x + B (((a : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω)
            (t.inf' ht fun k => x + B (((k : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω) :=
        funext fun ω => Finset.inf'_cons ht _
      rw [hrew]
      exact (measurable_const.add (hB_meas _ (hgrid_le m a ha_le))).min (ih ht_le)
    exact hinf _ _ (fun k hk => Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hdyadic : ∀ r : Set.Icc (0 : ℝ≥0) u, ∃ k : ℕ → ℕ, (∀ m, k m ≤ 2 ^ m) ∧
      Tendsto (fun m => ((k m : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) atTop (𝓝 r.val) := by
    rintro ⟨r, hr0, hru⟩
    by_cases hu0 : u = 0
    · subst hu0; have hr : r = 0 := le_antisymm hru hr0; subst hr
      exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
    · have hupos : (0 : ℝ) < (u : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero hu0)
      let q : ℝ := (r : ℝ) / (u : ℝ)
      have hq0 : 0 ≤ q := div_nonneg (NNReal.coe_nonneg r) hupos.le
      have hq1 : q ≤ 1 := (div_le_one hupos).mpr (NNReal.coe_le_coe.mpr hru)
      refine ⟨fun m => ⌊(2 : ℝ) ^ m * q⌋₊, fun m => ?_, ?_⟩
      · have h1 : (2 : ℝ) ^ m * q ≤ (2 : ℝ) ^ m := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m]
        exact Nat.floor_le_of_le (by exact_mod_cast h1)
      · rw [← NNReal.tendsto_coe]
        have hreal : Tendsto (fun m : ℕ => ((⌊(2 : ℝ) ^ m * q⌋₊ : ℝ) / (2 : ℝ) ^ m) * (u : ℝ))
            atTop (𝓝 (q * (u : ℝ))) := by
          refine Tendsto.mul_const (u : ℝ) ?_
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) ε hε
          refine ⟨N, fun m hm => ?_⟩
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          have hfl1 := Nat.floor_le (mul_nonneg h2pos.le hq0)
          have hfl2 := Nat.lt_floor_add_one ((2 : ℝ) ^ m * q)
          have hd : |(⌊(2 : ℝ) ^ m * q⌋₊ : ℝ) / (2 : ℝ) ^ m - q| ≤ (1 / 2 : ℝ) ^ m := by
            rw [abs_le]
            have h1 : (⌊(2 : ℝ) ^ m * q⌋₊ : ℝ) / (2 : ℝ) ^ m ≤ q := (div_le_iff₀ h2pos).mpr (by linarith)
            have h2 : q - (1 / 2 : ℝ) ^ m < (⌊(2 : ℝ) ^ m * q⌋₊ : ℝ) / (2 : ℝ) ^ m := by
              rw [lt_div_iff₀ h2pos, sub_mul, one_div, inv_pow, inv_mul_cancel₀ h2pos.ne']; linarith
            exact ⟨by linarith, by linarith⟩
          have hN' := hN m hm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
          rw [Real.dist_eq]; exact lt_of_le_of_lt hd hN'
        rw [div_mul_cancel₀ _ hupos.ne'] at hreal
        simpa using hreal
  have hset_eq : {ω | exitTime B x a b ω ≤ (u : ℝ≥0∞)} =
      {ω | (⨅ m : ℕ, loM m ω) ≤ a} ∪ {ω | b ≤ (⨆ m : ℕ, hiM m ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, exitTime_le_iff hB_cont]
    have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) u) := isCompact_Icc
    have hne : (Set.Icc (0 : ℝ≥0) u).Nonempty := ⟨0, le_rfl, bot_le⟩
    have hc : ContinuousOn (fun r : ℝ≥0 => x + B r ω) (Set.Icc 0 u) :=
      (continuous_const.add (hB_cont ω)).continuousOn
    obtain ⟨rMin, hrMin_mem, hrMin_le⟩ := hcomp.exists_isMinOn hne hc
    obtain ⟨rMax, hrMax_mem, hrMax_ge⟩ := hcomp.exists_isMaxOn hne hc
    have hlo_bdd : BddBelow (Set.range fun m : ℕ => loM m ω) := by
      refine ⟨x + B rMin ω, ?_⟩
      rintro _ ⟨m, rfl⟩
      refine Finset.le_inf' _ _ fun k hk =>
        hrMin_le ⟨bot_le, hgrid_le m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩
    have hhi_bdd : BddAbove (Set.range fun m : ℕ => hiM m ω) := by
      refine ⟨x + B rMax ω, ?_⟩
      rintro _ ⟨m, rfl⟩
      refine Finset.sup'_le _ _ fun k hk =>
        hrMax_ge ⟨bot_le, hgrid_le m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩
    have hlo_eq : (⨅ m : ℕ, loM m ω) = x + B rMin ω := by
      apply le_antisymm
      · obtain ⟨k, hk_le, hk_tend⟩ := hdyadic ⟨rMin, hrMin_mem⟩
        have hlim : Tendsto (fun m => x + B (((k m : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω) atTop (𝓝 (x + B rMin ω)) :=
          ((continuous_const.add (hB_cont ω)).tendsto rMin).comp hk_tend
        exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun m =>
          le_trans (ciInf_le hlo_bdd m) (Finset.inf'_le (s := Finset.range (2 ^ m + 1))
            (fun j => x + B (((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le m)))))
      · exact le_ciInf fun m => Finset.le_inf' _ _ fun k hk =>
          hrMin_le ⟨bot_le, hgrid_le m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩
    have hhi_eq : (⨆ m : ℕ, hiM m ω) = x + B rMax ω := by
      apply le_antisymm
      · exact ciSup_le fun m => Finset.sup'_le _ _ fun k hk =>
          hrMax_ge ⟨bot_le, hgrid_le m k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩
      · obtain ⟨k, hk_le, hk_tend⟩ := hdyadic ⟨rMax, hrMax_mem⟩
        have hlim : Tendsto (fun m => x + B (((k m : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω) atTop (𝓝 (x + B rMax ω)) :=
          ((continuous_const.add (hB_cont ω)).tendsto rMax).comp hk_tend
        exact le_of_tendsto hlim (Filter.Eventually.of_forall fun m =>
          le_trans (Finset.le_sup' (s := Finset.range (2 ^ m + 1))
            (fun j => x + B (((j : ℝ≥0) / (2 : ℝ≥0) ^ m) * u) ω)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk_le m)))) (le_ciSup hhi_bdd m))
    rw [hlo_eq, hhi_eq]
    constructor
    · rintro ⟨r, hr_mem, ha | hb⟩
      · exact Or.inl (le_trans (hrMin_le hr_mem) ha)
      · exact Or.inr (le_trans hb (hrMax_ge hr_mem))
    · rintro (ha | hb)
      · exact ⟨rMin, hrMin_mem, Or.inl ha⟩
      · exact ⟨rMax, hrMax_mem, Or.inr hb⟩
  rw [hset_eq]
  exact (measurableSet_le (Measurable.iInf hlo_meas) measurable_const).union
    (measurableSet_le measurable_const (Measurable.iSup hhi_meas))
lemma measurableSet_exitTime_le {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) (x a b : ℝ) (u : ℝ≥0) :
    @MeasurableSet Ω (browFilt B u) {ω | exitTime B x a b ω ≤ (u : ℝ≥0∞)} :=
  @measurableSet_exitTime_le_aux Ω (browFilt B u) B x a b u (fun _ h => measurable_browFilt_eval h) hB_cont
lemma measurableSet_stoppedExit_le {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) (x a b : ℝ) (t u : ℝ≥0) :
    @MeasurableSet Ω (browFilt B u) {ω | stoppedExit B x a b t ω ≤ u} := by
  by_cases htu : t ≤ u
  · have : {ω | stoppedExit B x a b t ω ≤ u} = Set.univ :=
      Set.eq_univ_of_forall fun ω => le_trans (stoppedExit_le B x a b t ω) htu
    rw [this]; exact MeasurableSet.univ
  · have hut : u < t := lt_of_not_ge htu
    have : {ω | stoppedExit B x a b t ω ≤ u} = {ω | exitTime B x a b ω ≤ (u : ℝ≥0∞)} := by
      ext ω
      change stoppedExit B x a b t ω ≤ u ↔ exitTime B x a b ω ≤ (u : ℝ≥0∞)
      rw [← ENNReal.coe_le_coe, coe_stoppedExit, min_le_iff, ENNReal.coe_le_coe]
      exact ⟨fun h => h.resolve_left htu, fun h => Or.inr h⟩
    rw [this]
    exact measurableSet_exitTime_le hB_cont x a b u
lemma measurable_exitTime {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hB_meas : ∀ t, Measurable (B t)) (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (x a b : ℝ) :
    Measurable (exitTime B x a b) := by
  refine measurable_of_Iic fun v => ?_
  by_cases hv : v = ∞
  · subst hv; simp
  · let u : ℝ≥0 := v.toNNReal
    have huv : v = (u : ℝ≥0∞) := (ENNReal.coe_toNNReal hv).symm
    rw [huv]
    exact browFilt_le hB_meas u _ (measurableSet_exitTime_le hB_cont x a b u)
lemma measurable_stoppedExit {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hB_meas : ∀ t, Measurable (B t)) (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (x a b : ℝ) (t : ℝ≥0) :
    Measurable (stoppedExit B x a b t) := by
  exact ENNReal.measurable_toNNReal.comp (measurable_const.min (measurable_exitTime hB_meas hB_cont x a b))
private def hermite5 (t : ℝ) : ℝ :=
  if t ≤ 0 then 1 else if t ≤ 1 then 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5 else 0
private def hermite5' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then -30 * t ^ 2 + 60 * t ^ 3 - 30 * t ^ 4 else 0
private def hermite5'' (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then -60 * t + 180 * t ^ 2 - 120 * t ^ 3 else 0
private lemma hermite5_deriv_all (t : ℝ) : HasDerivAt hermite5 (hermite5' t) t := by
  let p : ℝ → ℝ := fun s => 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5
  let p' : ℝ → ℝ := fun s => -30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4
  have hp_deriv : ∀ s, HasDerivAt p (p' s) s := fun s => by
    have h1 := ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 3 s).const_mul 10)).add
      ((hasDerivAt_pow 4 s).const_mul 15) |>.sub ((hasDerivAt_pow 5 s).const_mul 6)
    exact h1.congr_deriv (by dsimp only [p']; norm_num; ring)
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 t := isOpen_Iio.mem_nhds ht0
    have heq : hermite5 =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [hmem] with s hs
      have hs0 : s ≤ 0 := (Set.mem_Iio.mp hs).le
      simp [hermite5, hs0]
    have h0 : hermite5' t = 0 := by simp [hermite5', ht0.le]
    rw [h0]; exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq
  · have hleft : HasDerivWithinAt hermite5 0 (Set.Iic 0) 0 := by
      have heq : Set.EqOn hermite5 (fun _ => (1 : ℝ)) (Set.Iic 0) := fun s hs => by
        have hs0 : s ≤ 0 := Set.mem_Iic.mp hs; simp [hermite5, hs0]
      exact (hasDerivWithinAt_const 0 (Set.Iic 0) (1 : ℝ)).congr heq (by simp [hermite5])
    have hright : HasDerivWithinAt hermite5 0 (Set.Ici 0) 0 := by
      have hev : hermite5 =ᶠ[𝓝[≥] 0] p := by
        filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with s ⟨hs0, hs1⟩
        by_cases h0 : s = 0
        · subst h0; simp [hermite5, p]
        · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h0)
          simp [hermite5, p, not_le.mpr hspos, hs1.le]
      have h0 : p' 0 = 0 := by norm_num [p']
      exact (h0 ▸ (hp_deriv 0).hasDerivWithinAt).congr_of_eventuallyEq hev (by simp [hermite5, p])
    have h0 : hermite5' 0 = 0 := by simp [hermite5']
    rw [h0]
    have hu := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩
      have heq : hermite5 =ᶠ[𝓝 t] p := by
        filter_upwards [hmem] with s ⟨hs0, hs1⟩; simp [hermite5, p, not_le.mpr hs0, hs1.le]
      have h1 : hermite5' t = p' t := by simp [hermite5', p', not_le.mpr ht0, ht1.le]
      rw [h1]; exact (hp_deriv t).congr_of_eventuallyEq heq
    · have hleft : HasDerivWithinAt hermite5 0 (Set.Iic 1) 1 := by
        have hev : hermite5 =ᶠ[𝓝[≤] 1] p := by
          filter_upwards [Ioc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1)] with s ⟨hs0, hs1⟩
          simp [hermite5, p, not_le.mpr hs0, hs1]
        have h1 : p' 1 = 0 := by norm_num [p']
        exact (h1 ▸ (hp_deriv 1).hasDerivWithinAt).congr_of_eventuallyEq hev (by simp [hermite5, p])
      have hright : HasDerivWithinAt hermite5 0 (Set.Ici 1) 1 := by
        have heq : Set.EqOn hermite5 (fun _ => (0 : ℝ)) (Set.Ici 1) := fun s hs => by
          by_cases h1 : s = 1
          · subst h1; simp [hermite5]; norm_num
          · have hlt : 1 < s := lt_of_le_of_ne (Set.mem_Ici.mp hs) (Ne.symm h1)
            simp [hermite5, not_le.mpr (lt_trans zero_lt_one hlt), not_le.mpr hlt]
        exact (hasDerivWithinAt_const 1 (Set.Ici 1) (0 : ℝ)).congr heq (by simp [hermite5]; norm_num)
      have h1 : hermite5' 1 = 0 := by simp [hermite5']; norm_num
      rw [h1]
      have hu := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · have hmem : Set.Ioi (1 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht1
      have heq : hermite5 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hmem] with s hs
        have hs1 : 1 < s := Set.mem_Ioi.mp hs
        simp [hermite5, not_le.mpr (lt_trans zero_lt_one hs1), not_le.mpr hs1]
      have h1 : hermite5' t = 0 := by simp [hermite5', not_le.mpr ht0, not_le.mpr ht1]
      rw [h1]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
private lemma hermite5'_deriv_all (t : ℝ) : HasDerivAt hermite5' (hermite5'' t) t := by
  let q : ℝ → ℝ := fun s => -30 * s ^ 2 + 60 * s ^ 3 - 30 * s ^ 4
  let q' : ℝ → ℝ := fun s => -60 * s + 180 * s ^ 2 - 120 * s ^ 3
  have hq_deriv : ∀ s, HasDerivAt q (q' s) s := fun s => by
    have h1 := (((hasDerivAt_pow 2 s).const_mul (-30)).add ((hasDerivAt_pow 3 s).const_mul 60)).sub
      ((hasDerivAt_pow 4 s).const_mul 30)
    exact h1.congr_deriv (by dsimp only [q']; norm_num; ring)
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 t := isOpen_Iio.mem_nhds ht0
    have heq : hermite5' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [hmem] with s hs
      have hs0 : s ≤ 0 := (Set.mem_Iio.mp hs).le
      simp [hermite5', hs0]
    have h0 : hermite5'' t = 0 := by simp [hermite5'', ht0.le]
    rw [h0]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · have hleft : HasDerivWithinAt hermite5' 0 (Set.Iic 0) 0 := by
      have heq : Set.EqOn hermite5' (fun _ => (0 : ℝ)) (Set.Iic 0) := fun s hs => by
        have hs0 : s ≤ 0 := Set.mem_Iic.mp hs; simp [hermite5', hs0]
      exact (hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr heq (by simp [hermite5'])
    have hright : HasDerivWithinAt hermite5' 0 (Set.Ici 0) 0 := by
      have hev : hermite5' =ᶠ[𝓝[≥] 0] q := by
        filter_upwards [Ico_mem_nhdsGE (zero_lt_one : (0 : ℝ) < 1)] with s ⟨hs0, hs1⟩
        by_cases h0 : s = 0
        · subst h0; simp [hermite5', q]
        · simp [hermite5', q, not_le.mpr (lt_of_le_of_ne hs0 (Ne.symm h0)), hs1.le]
      have h0 : q' 0 = 0 := by norm_num [q']
      exact (h0 ▸ (hq_deriv 0).hasDerivWithinAt).congr_of_eventuallyEq hev (by simp [hermite5', q])
    have h0 : hermite5'' 0 = 0 := by simp [hermite5'']
    rw [h0]
    have hu := hleft.union hright
    rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩
      have heq : hermite5' =ᶠ[𝓝 t] q := by
        filter_upwards [hmem] with s ⟨hs0, hs1⟩; simp [hermite5', q, not_le.mpr hs0, hs1.le]
      have h1 : hermite5'' t = q' t := by simp [hermite5'', q', not_le.mpr ht0, ht1.le]
      rw [h1]; exact (hq_deriv t).congr_of_eventuallyEq heq
    · have hleft : HasDerivWithinAt hermite5' 0 (Set.Iic 1) 1 := by
        have hev : hermite5' =ᶠ[𝓝[≤] 1] q := by
          filter_upwards [Ioc_mem_nhdsLE (zero_lt_one : (0 : ℝ) < 1)] with s ⟨hs0, hs1⟩
          simp [hermite5', q, not_le.mpr hs0, hs1]
        have h1 : q' 1 = 0 := by norm_num [q']
        exact (h1 ▸ (hq_deriv 1).hasDerivWithinAt).congr_of_eventuallyEq hev (by simp [hermite5', q])
      have hright : HasDerivWithinAt hermite5' 0 (Set.Ici 1) 1 := by
        have heq : Set.EqOn hermite5' (fun _ => (0 : ℝ)) (Set.Ici 1) := fun s hs => by
          by_cases h1 : s = 1
          · subst h1; simp [hermite5']; norm_num
          · have hlt : 1 < s := lt_of_le_of_ne (Set.mem_Ici.mp hs) (Ne.symm h1)
            simp [hermite5', not_le.mpr (lt_trans zero_lt_one hlt), not_le.mpr hlt]
        exact (hasDerivWithinAt_const 1 (Set.Ici 1) (0 : ℝ)).congr heq (by simp [hermite5']; norm_num)
      have h1 : hermite5'' 1 = 0 := by simp [hermite5'']; norm_num
      rw [h1]
      have hu := hleft.union hright
      rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    · have hmem : Set.Ioi (1 : ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht1
      have heq : hermite5' =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [hmem] with s hs
        have hs1 : 1 < s := Set.mem_Ioi.mp hs
        simp [hermite5', not_le.mpr (lt_trans zero_lt_one hs1), not_le.mpr hs1]
      have h1 : hermite5'' t = 0 := by simp [hermite5'', not_le.mpr ht0, not_le.mpr ht1]
      rw [h1]; exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
private lemma hermite5''_continuous : Continuous hermite5'' := by
  rw [continuous_iff_continuousAt]
  intro t
  let r : ℝ → ℝ := fun s => -60 * s + 180 * s ^ 2 - 120 * s ^ 3
  have hr_cont : Continuous r := by continuity
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds ht0] with s hs
    have hs0 : s ≤ 0 := (Set.mem_Iio.mp hs).le
    simp [hermite5'', hs0]
  · rw [ContinuousAt, show hermite5'' 0 = 0 by simp [hermite5'']]
    refine Metric.tendsto_nhds_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hδ_r⟩ := Metric.continuousAt_iff.mp (hr_cont.continuousAt (x := 0)) ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs => ?_⟩
    by_cases hs0 : s ≤ 0
    · simpa [hermite5'', hs0] using hε
    · have hs1 : s ≤ 1 := by
        rw [Real.dist_eq, sub_zero, abs_lt] at hs; linarith [(min_le_right δ 1)]
      have hEq : hermite5'' s = r s := by simp [hermite5'', r, hs0, hs1]
      rw [hEq]; simpa [r] using hδ_r (lt_of_lt_of_le hs (min_le_left δ 1))
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · refine hr_cont.continuousAt.congr ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with s ⟨hs0, hs1⟩
      simp [hermite5'', r, not_le.mpr hs0, hs1.le]
    · rw [ContinuousAt, show hermite5'' 1 = 0 by simp [hermite5'']; norm_num]
      refine Metric.tendsto_nhds_nhds.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, hδ_r⟩ := Metric.continuousAt_iff.mp (hr_cont.continuousAt (x := 1)) ε hε
      refine ⟨min δ 1, lt_min hδ zero_lt_one, fun s hs => ?_⟩
      by_cases hs1 : s ≤ 1
      · have hs0 : 0 < s := by
          rw [Real.dist_eq, abs_lt] at hs; linarith [min_le_right δ 1]
        have hEq : hermite5'' s = r s := by simp [hermite5'', r, not_le.mpr hs0, hs1]
        have hr1 : r 1 = 0 := by norm_num [r]
        rw [hEq, ← hr1]; exact hδ_r (lt_of_lt_of_le hs (min_le_left δ 1))
      · have hEq : hermite5'' s = 0 := by
          have hgt : 1 < s := lt_of_not_ge hs1
          simp [hermite5'', not_le.mpr (lt_trans zero_lt_one hgt), hs1]
        simpa [hEq] using hε
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht1] with s hs
      have hs' : 1 < s := Set.mem_Ioi.mp hs
      simp [hermite5'', not_le.mpr (lt_trans zero_lt_one hs'), not_le.mpr hs']
lemma exists_C2_bounded_cutoff (a b : ℝ) {g g' g'' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hg''_cont : Continuous g'') :
    ∃ G G' G'' : ℝ → ℝ,
      (∀ z, HasDerivAt G (G' z) z) ∧
      (∀ z, HasDerivAt G' (G'' z) z) ∧
      Continuous G'' ∧
      (∃ C, ∀ z, |G z| ≤ C ∧ |G' z| ≤ C ∧ |G'' z| ≤ C) ∧
      (∀ z ∈ Set.Icc a b, G z = g z ∧ G' z = g' z ∧ G'' z = g'' z) := by
  let η : ℝ → ℝ := fun z => hermite5 (a - z) * hermite5 (z - b)
  let η' : ℝ → ℝ := fun z => (-hermite5' (a - z)) * hermite5 (z - b) + hermite5 (a - z) * hermite5' (z - b)
  let η'' : ℝ → ℝ := fun z =>
    hermite5'' (a - z) * hermite5 (z - b) - 2 * hermite5' (a - z) * hermite5' (z - b) +
      hermite5 (a - z) * hermite5'' (z - b)
  have hη : ∀ z, HasDerivAt η (η' z) z := fun z => by
    have h1 : HasDerivAt (fun s => hermite5 (a - s)) (-hermite5' (a - z)) z := by
      have ha : HasDerivAt (fun s => a - s) (-1) z := (hasDerivAt_id z).const_sub a
      exact ((hermite5_deriv_all (a - z)).comp z ha).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => hermite5 (s - b)) (hermite5' (z - b)) z := by
      have hb : HasDerivAt (fun s => s - b) 1 z := (hasDerivAt_id z).sub_const b
      exact ((hermite5_deriv_all (z - b)).comp z hb).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by dsimp only [η'])
  have hη' : ∀ z, HasDerivAt η' (η'' z) z := fun z => by
    have h1a : HasDerivAt (fun s => -hermite5' (a - s)) (hermite5'' (a - z)) z := by
      have ha : HasDerivAt (fun s => a - s) (-1) z := (hasDerivAt_id z).const_sub a
      exact (((hermite5'_deriv_all (a - z)).comp z ha).neg).congr_deriv (by ring)
    have h1b : HasDerivAt (fun s => hermite5 (s - b)) (hermite5' (z - b)) z := by
      have hb : HasDerivAt (fun s => s - b) 1 z := (hasDerivAt_id z).sub_const b
      exact ((hermite5_deriv_all (z - b)).comp z hb).congr_deriv (by ring)
    have h2a : HasDerivAt (fun s => hermite5 (a - s)) (-hermite5' (a - z)) z := by
      have ha : HasDerivAt (fun s => a - s) (-1) z := (hasDerivAt_id z).const_sub a
      exact ((hermite5_deriv_all (a - z)).comp z ha).congr_deriv (by ring)
    have h2b : HasDerivAt (fun s => hermite5' (s - b)) (hermite5'' (z - b)) z := by
      have hb : HasDerivAt (fun s => s - b) 1 z := (hasDerivAt_id z).sub_const b
      exact ((hermite5'_deriv_all (z - b)).comp z hb).congr_deriv (by ring)
    exact ((h1a.mul h1b).add (h2a.mul h2b)).congr_deriv (by dsimp only [η'']; ring)
  have hη_cont : Continuous η := continuous_iff_continuousAt.mpr fun z => (hη z).continuousAt
  have hη'_cont : Continuous η' := continuous_iff_continuousAt.mpr fun z => (hη' z).continuousAt
  have hη''_cont : Continuous η'' := by
    have hc1 : Continuous (fun z => hermite5 (a - z)) :=
      (continuous_iff_continuousAt.mpr fun s => (hermite5_deriv_all s).continuousAt).comp (continuous_const.sub continuous_id)
    have hc2 : Continuous (fun z => hermite5 (z - b)) :=
      (continuous_iff_continuousAt.mpr fun s => (hermite5_deriv_all s).continuousAt).comp (continuous_id.sub continuous_const)
    have hc1' : Continuous (fun z => hermite5' (a - z)) :=
      (continuous_iff_continuousAt.mpr fun s => (hermite5'_deriv_all s).continuousAt).comp (continuous_const.sub continuous_id)
    have hc2' : Continuous (fun z => hermite5' (z - b)) :=
      (continuous_iff_continuousAt.mpr fun s => (hermite5'_deriv_all s).continuousAt).comp (continuous_id.sub continuous_const)
    have hc1'' : Continuous (fun z => hermite5'' (a - z)) :=
      hermite5''_continuous.comp (continuous_const.sub continuous_id)
    have hc2'' : Continuous (fun z => hermite5'' (z - b)) :=
      hermite5''_continuous.comp (continuous_id.sub continuous_const)
    exact ((hc1''.mul hc2).sub ((continuous_const.mul hc1').mul hc2')).add (hc1.mul hc2'')
  let G : ℝ → ℝ := fun z => η z * g z
  let G' : ℝ → ℝ := fun z => η' z * g z + η z * g' z
  let G'' : ℝ → ℝ := fun z => η'' z * g z + 2 * η' z * g' z + η z * g'' z
  have hG : ∀ z, HasDerivAt G (G' z) z := fun z => ((hη z).mul (hg z)).congr_deriv (by dsimp only [G'])
  have hG' : ∀ z, HasDerivAt G' (G'' z) z := fun z =>
    ((((hη' z).mul (hg z)).add ((hη z).mul (hg' z)))).congr_deriv (by dsimp only [G'']; ring)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  have hg'_cont : Continuous g' := continuous_iff_continuousAt.mpr fun z => (hg' z).continuousAt
  have hG_cont : Continuous G := hη_cont.mul hg_cont
  have hG'_cont : Continuous G' := (hη'_cont.mul hg_cont).add (hη_cont.mul hg'_cont)
  have hG''_cont : Continuous G'' := ((hη''_cont.mul hg_cont).add ((continuous_const.mul hη'_cont).mul hg'_cont)).add
    (hη_cont.mul hg''_cont)
  have hvanish : ∀ z, z ∉ Set.Icc (a - 1) (b + 1) → η z = 0 ∧ η' z = 0 ∧ η'' z = 0 := by
    intro z hz
    simp only [Set.mem_Icc, not_and_or, not_le] at hz
    rcases hz with hlt | hgt
    · have h0 : ¬ (a - z ≤ 0) := by linarith
      have h1' : ¬ (a - z ≤ 1) := by linarith
      have ha0 : hermite5 (a - z) = 0 := by simp [hermite5, h0, h1']
      have ha1 : hermite5' (a - z) = 0 := by simp [hermite5', h0, h1']
      have ha2 : hermite5'' (a - z) = 0 := by simp [hermite5'', h0, h1']
      simp [η, η', η'', ha0, ha1, ha2]
    · have h0 : ¬ (z - b ≤ 0) := by linarith
      have h1' : ¬ (z - b ≤ 1) := by linarith
      have hb0 : hermite5 (z - b) = 0 := by simp [hermite5, h0, h1']
      have hb1 : hermite5' (z - b) = 0 := by simp [hermite5', h0, h1']
      have hb2 : hermite5'' (z - b) = 0 := by simp [hermite5'', h0, h1']
      simp [η, η', η'', hb0, hb1, hb2]
  have hcomp : IsCompact (Set.Icc (a - 1) (b + 1)) := isCompact_Icc
  obtain ⟨C0, hC0⟩ := hcomp.exists_bound_of_continuousOn hG_cont.continuousOn
  obtain ⟨C1, hC1⟩ := hcomp.exists_bound_of_continuousOn hG'_cont.continuousOn
  obtain ⟨C2, hC2⟩ := hcomp.exists_bound_of_continuousOn hG''_cont.continuousOn
  let C : ℝ := max (max (max C0 C1) C2) 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  refine ⟨G, G', G'', hG, hG', hG''_cont, ⟨C, fun z => ?_⟩, fun z hz => ?_⟩
  · by_cases hmem : z ∈ Set.Icc (a - 1) (b + 1)
    · refine ⟨?_, ?_, ?_⟩
      · exact le_trans (by simpa [Real.norm_eq_abs] using hC0 z hmem)
          (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
      · exact le_trans (by simpa [Real.norm_eq_abs] using hC1 z hmem)
          (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
      · exact le_trans (by simpa [Real.norm_eq_abs] using hC2 z hmem)
          (le_trans (le_max_right _ _) (le_max_left _ _))
    · obtain ⟨h0, h1, h2⟩ := hvanish z hmem
      simp [G, G', G'', h0, h1, h2, hC_nn]
  · have ha : a - z ≤ 0 := by linarith [hz.1]
    have hb : z - b ≤ 0 := by linarith [hz.2]
    have ha0 : hermite5 (a - z) = 1 := by simp [hermite5, ha]
    have hb0 : hermite5 (z - b) = 1 := by simp [hermite5, hb]
    have ha1 : hermite5' (a - z) = 0 := by simp [hermite5', ha]
    have hb1 : hermite5' (z - b) = 0 := by simp [hermite5', hb]
    have ha2 : hermite5'' (a - z) = 0 := by simp [hermite5'', ha]
    have hb2 : hermite5'' (z - b) = 0 := by simp [hermite5'', hb]
    have h0 : η z = 1 := by simp [η, ha0, hb0]
    have h1 : η' z = 0 := by simp [η', ha1, hb1]
    have h2 : η'' z = 0 := by simp [η'', ha1, hb1, ha2, hb2]
    simp [G, G', G'', h0, h1, h2]
lemma dynkin_C2_bounded_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (x : ℝ) (u₀ δT : ℝ≥0) {E' : Set Ω} (hE'_f : @MeasurableSet Ω (browFilt B u₀) E')
    {τ : Ω → ℝ≥0} (hτ_le : ∀ ω, τ ω ≤ δT)
    (hτ_st : ∀ r : ℝ≥0, @MeasurableSet Ω (browFilt B (u₀ + r)) {ω | τ ω ≤ r})
    {G G' G'' : ℝ → ℝ} (hG : ∀ z, HasDerivAt G (G' z) z)
    (hG' : ∀ z, HasDerivAt G' (G'' z) z) (hG''_cont : Continuous G'')
    (hG_bdd : ∃ C, ∀ z, |G z| ≤ C ∧ |G' z| ≤ C ∧ |G'' z| ≤ C) :
    (∫ ω in E', (G (x + B (u₀ + τ ω) ω) - G (x + B u₀ ω)) ∂P) =
      (1 / 2 : ℝ) * ∫ ω in E',
        (∫ s in (u₀ : ℝ)..((u₀ + τ ω : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) ∂P := by
  obtain ⟨C, hC⟩ := hG_bdd
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0).1
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun z => (hG z).continuousAt
  by_cases hδ0 : δT = 0
  · subst hδ0
    have hτ0 : ∀ ω, τ ω = 0 := fun ω => le_antisymm (hτ_le ω) bot_le
    simp [hτ0]
  have hδ_pos : (0 : ℝ≥0) < δT := pos_of_ne_zero hδ0
  classical
  let N : ℕ → ℕ := fun m => 2 ^ m
  let h : ℕ → ℝ≥0 := fun m => δT / (2 : ℝ≥0) ^ m
  have hNT : ∀ m, (N m : ℝ≥0) * h m = δT := fun m => by
    dsimp only [N, h]; push_cast; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
  let σ : ℕ → Ω → ℕ := fun m ω =>
    Nat.find (⟨N m, by simpa [hNT m] using hτ_le ω⟩ : ∃ k : ℕ, τ ω ≤ (k : ℝ≥0) * h m)
  have hσ_iff : ∀ m ω k, σ m ω ≤ k ↔ τ ω ≤ (k : ℝ≥0) * h m := fun m ω k =>
    ⟨fun hle => le_trans (Nat.find_spec (⟨N m, by simpa [hNT m] using hτ_le ω⟩ : ∃ j : ℕ, τ ω ≤ (j : ℝ≥0) * h m))
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) bot_le),
     fun hle => Nat.find_min' _ hle⟩
  have hσ_le_N : ∀ m ω, σ m ω ≤ N m := fun m ω =>
    (hσ_iff m ω (N m)).mpr (by simpa [hNT m] using hτ_le ω)
  have hσ_tend : ∀ ω, Tendsto (fun m => u₀ + (σ m ω : ℝ≥0) * h m) atTop (𝓝 (u₀ + τ ω)) := by
    intro ω
    refine tendsto_const_nhds.add ?_
    rw [← NNReal.tendsto_coe, Metric.tendsto_atTop]
    intro ε hε
    have hgeom : Tendsto (fun m : ℕ => (δT : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (δT : ℝ)
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
    refine ⟨M0, fun m hm => ?_⟩
    have hlow : τ ω ≤ (σ m ω : ℝ≥0) * h m := (hσ_iff m ω (σ m ω)).mp le_rfl
    have hup : (σ m ω : ℝ≥0) * h m ≤ τ ω + h m := by
      cases hk : σ m ω with
      | zero => simp
      | succ j =>
          have hnot : ¬ (τ ω ≤ (j : ℝ≥0) * h m) := by rw [← hσ_iff m ω j, hk]; omega
          have hcast : ((j + 1 : ℕ) : ℝ≥0) * h m = (j : ℝ≥0) * h m + h m := by push_cast; ring
          rw [hcast]; exact add_le_add (lt_of_not_ge hnot).le le_rfl
    have hdist : |(((σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ) - (τ ω : ℝ)| ≤ (h m : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hlow))]
      have hup' : (((σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ) ≤ (τ ω : ℝ) + (h m : ℝ) := by exact_mod_cast hup
      linarith
    have hh_eq : (h m : ℝ) = (δT : ℝ) * (1 / 2 : ℝ) ^ m := by
      dsimp only [h]; push_cast; rw [one_div, inv_pow, div_eq_mul_inv]
    have hM' := hM0 m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hM'
    rw [Real.dist_eq]; exact lt_of_le_of_lt (hh_eq ▸ hdist) hM'
  have hEq_m : ∀ m : ℕ,
      (∫ ω in E', (G (x + B (u₀ + (σ m ω : ℝ≥0) * h m) ω) - G (x + B u₀ ω)) ∂P) =
        (1 / 2 : ℝ) * ∫ ω in E',
          (∫ s in (u₀ : ℝ)..((u₀ + (σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) ∂P := by
    intro m
    have htelL : ∀ ω, G (x + B (u₀ + (σ m ω : ℝ≥0) * h m) ω) - G (x + B u₀ ω) =
        ∑ k ∈ Finset.range (N m), Set.indicator {ω' | k < σ m ω'}
          (fun ω' => G (x + B ((u₀ + (k : ℝ≥0) * h m) + h m) ω') - G (x + B (u₀ + (k : ℝ≥0) * h m) ω')) ω := by
      intro ω
      have hsum : ∀ n : ℕ,
          G (x + B (u₀ + (n : ℝ≥0) * h m) ω) - G (x + B u₀ ω) =
            ∑ k ∈ Finset.range n,
              (G (x + B ((u₀ + (k : ℝ≥0) * h m) + h m) ω) - G (x + B (u₀ + (k : ℝ≥0) * h m) ω)) := by
        intro n
        induction n with
        | zero => simp
        | succ j ih =>
            rw [Finset.sum_range_succ]
            have hcast : u₀ + ((j + 1 : ℕ) : ℝ≥0) * h m = (u₀ + (j : ℝ≥0) * h m) + h m := by push_cast; ring
            rw [hcast]; linarith
      rw [hsum (σ m ω), ← Finset.sum_subset (Finset.range_mono (hσ_le_N m ω))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Set.indicator_of_mem (show ω ∈ ({ω' | k < σ m ω'} : Set Ω) from Finset.mem_range.mp hk)]
      · intro k _ hnot
        have hge : ¬ (k < σ m ω) := fun hlt => hnot (Finset.mem_range.mpr hlt)
        exact Set.indicator_of_notMem (show ω ∉ ({ω' | k < σ m ω'} : Set Ω) from hge)
          (fun ω' => G (x + B ((u₀ + (k : ℝ≥0) * h m) + h m) ω') - G (x + B (u₀ + (k : ℝ≥0) * h m) ω'))
    have htelR : ∀ ω,
        (∫ s in (u₀ : ℝ)..((u₀ + (σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) =
          ∑ k ∈ Finset.range (N m), Set.indicator {ω' | k < σ m ω'}
            (fun ω' => ∫ r in (0 : ℝ)..(h m : ℝ), G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + r).toNNReal ω')) ω := by
      intro ω
      have hcont_s : Continuous (fun s : ℝ => G'' (x + B s.toNNReal ω)) :=
        hG''_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
      have hsum : ∀ n : ℕ,
          (∫ s in (u₀ : ℝ)..((u₀ + (n : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) =
            ∑ k ∈ Finset.range n,
              ∫ r in (0 : ℝ)..(h m : ℝ), G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + r).toNNReal ω) := by
        intro n
        induction n with
        | zero => simp
        | succ j ih =>
            rw [Finset.sum_range_succ, ← ih]
            have hcast : (u₀ + ((j + 1 : ℕ) : ℝ≥0) * h m : ℝ≥0) = (u₀ + (j : ℝ≥0) * h m) + h m := by push_cast; ring
            rw [hcast, NNReal.coe_add]
            have hsplit := intervalIntegral.integral_add_adjacent_intervals
              (hcont_s.intervalIntegrable (μ := volume) (u₀ : ℝ) ((u₀ + (j : ℝ≥0) * h m : ℝ≥0) : ℝ))
              (hcont_s.intervalIntegrable (μ := volume) ((u₀ + (j : ℝ≥0) * h m : ℝ≥0) : ℝ)
                (((u₀ + (j : ℝ≥0) * h m : ℝ≥0) : ℝ) + (h m : ℝ)))
            rw [← hsplit]
            congr 1
            simpa [add_zero] using (intervalIntegral.integral_comp_add_left
              (fun s => G'' (x + B s.toNNReal ω)) (((u₀ + (j : ℝ≥0) * h m : ℝ≥0) : ℝ))
              (a := 0) (b := (h m : ℝ))).symm
      rw [hsum (σ m ω), ← Finset.sum_subset (Finset.range_mono (hσ_le_N m ω))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Set.indicator_of_mem (show ω ∈ ({ω' | k < σ m ω'} : Set Ω) from Finset.mem_range.mp hk)]
      · intro k _ hnot
        have hge : ¬ (k < σ m ω) := fun hlt => hnot (Finset.mem_range.mpr hlt)
        exact Set.indicator_of_notMem (show ω ∉ ({ω' | k < σ m ω'} : Set Ω) from hge)
          (fun ω' => ∫ r in (0 : ℝ)..(h m : ℝ), G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + r).toNNReal ω'))
    have hEk_st : ∀ k : ℕ, @MeasurableSet Ω (browFilt B (u₀ + (k : ℝ≥0) * h m)) {ω | k < σ m ω} := by
      intro k
      have : {ω | k < σ m ω} = ({ω | τ ω ≤ (k : ℝ≥0) * h m} : Set Ω)ᶜ := by
        ext ω; change k < σ m ω ↔ ¬ (τ ω ≤ (k : ℝ≥0) * h m); rw [← hσ_iff, not_le]
      rw [this]; exact (hτ_st ((k : ℝ≥0) * h m)).compl
    have hEk_meas : ∀ k, MeasurableSet {ω | k < σ m ω} :=
      fun k => browFilt_le hB_meas _ _ (hEk_st k)
    have hslice : ∀ k ∈ Finset.range (N m),
        (∫ ω in E' ∩ {ω' | k < σ m ω'},
            (G (x + B ((u₀ + (k : ℝ≥0) * h m) + h m) ω) - G (x + B (u₀ + (k : ℝ≥0) * h m) ω)) ∂P) =
          (1 / 2 : ℝ) * ∫ ω in E' ∩ {ω' | k < σ m ω'},
            (∫ r in (0 : ℝ)..(h m : ℝ), G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + r).toNNReal ω)) ∂P := by
      intro k _
      let uk : ℝ≥0 := u₀ + (k : ℝ≥0) * h m
      let Ek : Set Ω := E' ∩ {ω' | k < σ m ω'}
      have hEk_f : @MeasurableSet Ω (browFilt B uk) Ek :=
        (browFilt_mono (le_self_add : u₀ ≤ uk) E' hE'_f).inter (hEk_st k)
      have hstep1 := setIntegral_brownian_step hB hB_meas x uk (h m) hEk_f
        hG_cont.measurable ⟨C, fun z => (hC z).1⟩
      have hint1 : IntegrableOn (fun ω => G (x + B (uk + h m) ω)) Ek P :=
        (Integrable.of_bound (hG_cont.measurable.comp (measurable_const.add (hB_meas _))).aestronglyMeasurable
          C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (hC _).1)).integrableOn
      have hint2 : IntegrableOn (fun ω => G (x + B uk ω)) Ek P :=
        (Integrable.of_bound (hG_cont.measurable.comp (measurable_const.add (hB_meas _))).aestronglyMeasurable
          C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (hC _).1)).integrableOn
      have hheat_int : IntegrableOn
          (fun ω => ∫ z, G (x + B uk ω + z) ∂(gaussianReal 0 (h m))) Ek P := by
        refine (Integrable.of_bound ?_ C (ae_of_all _ fun ω => ?_)).integrableOn
        · have hm : Measurable (fun p : Ω × ℝ => G (x + B uk p.1 + p.2)) :=
            hG_cont.measurable.comp ((measurable_const.add ((hB_meas _).comp measurable_fst)).add measurable_snd)
          exact hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        · calc ‖∫ z, G (x + B uk ω + z) ∂(gaussianReal 0 (h m))‖
              ≤ ∫ z, ‖G (x + B uk ω + z)‖ ∂(gaussianReal 0 (h m)) := norm_integral_le_integral_norm _
            _ ≤ ∫ _z, C ∂(gaussianReal 0 (h m)) :=
                integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const C)
                  (ae_of_all _ fun z => by dsimp only; rw [Real.norm_eq_abs]; exact (hC _).1)
            _ = C := by simp
      rw [integral_sub hint1 hint2, hstep1, ← integral_sub hheat_int hint2]
      have hheat_pt : ∀ ω,
          (∫ z, G (x + B uk ω + z) ∂(gaussianReal 0 (h m))) - G (x + B uk ω) =
            (1 / 2 : ℝ) * ∫ r in (0 : ℝ)..(h m : ℝ),
              ∫ z, G'' (x + B uk ω + z) ∂(gaussianReal 0 r.toNNReal) := fun ω =>
        gaussian_heat_eq hG hG' hG''_cont ⟨C, hC⟩ (x + B uk ω) (h m)
      simp_rw [hheat_pt, integral_const_mul]
      congr 1
      let μr : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (h m : ℝ))
      have : IsFiniteMeasure μr := ⟨by simp [μr, Real.volume_Ioc]⟩
      have hrew1 : ∀ ω,
          (∫ r in (0 : ℝ)..(h m : ℝ), ∫ z, G'' (x + B uk ω + z) ∂(gaussianReal 0 r.toNNReal)) =
            ∫ r, (∫ z, G'' (x + B uk ω + z) ∂(gaussianReal 0 r.toNNReal)) ∂μr := fun ω =>
        intervalIntegral.integral_of_le (NNReal.coe_nonneg _)
      have hrew2 : ∀ ω,
          (∫ r in (0 : ℝ)..(h m : ℝ), G'' (x + B ((uk : ℝ) + r).toNNReal ω)) =
            ∫ r, G'' (x + B ((uk : ℝ) + r).toNNReal ω) ∂μr := fun ω =>
        intervalIntegral.integral_of_le (NNReal.coe_nonneg _)
      change (∫ ω in Ek, (∫ r in (0 : ℝ)..(h m : ℝ), ∫ z, G'' (x + B uk ω + z) ∂(gaussianReal 0 r.toNNReal)) ∂P) =
          ∫ ω in Ek, (∫ r in (0 : ℝ)..(h m : ℝ), G'' (x + B ((uk : ℝ) + r).toNNReal ω)) ∂P
      simp_rw [hrew1, hrew2]
      have hF1_int : Integrable
          (fun p : Ω × ℝ => ∫ z, G'' (x + B uk p.1 + z) ∂(gaussianReal 0 p.2.toNNReal))
          ((P.restrict Ek).prod μr) := by
        have hrew_std : (fun p : Ω × ℝ => ∫ z, G'' (x + B uk p.1 + z) ∂(gaussianReal 0 p.2.toNNReal)) =
            fun p : Ω × ℝ => ∫ w, G'' (x + B uk p.1 + Real.sqrt (p.2.toNNReal : ℝ) * w) ∂(gaussianReal 0 1) := by
          funext ⟨ω, r⟩
          exact integral_gaussianReal_eq_std (hG''_cont.comp (continuous_const.add continuous_id)).measurable
        rw [hrew_std]
        have hm3 : Measurable (fun q : (Ω × ℝ) × ℝ =>
            G'' (x + B uk q.1.1 + Real.sqrt (q.1.2.toNNReal : ℝ) * q.2)) :=
          hG''_cont.measurable.comp
            ((measurable_const.add ((hB_meas _).comp (measurable_fst.comp measurable_fst))).add
              ((Real.continuous_sqrt.measurable.comp
                (NNReal.continuous_coe.measurable.comp
                  (continuous_real_toNNReal.measurable.comp (measurable_snd.comp measurable_fst)))).mul measurable_snd))
        refine Integrable.of_bound hm3.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable C (ae_of_all _ fun ⟨ω, r⟩ => ?_)
        calc ‖∫ w, G'' (x + B uk ω + Real.sqrt (r.toNNReal : ℝ) * w) ∂(gaussianReal 0 1)‖
            ≤ ∫ w, ‖G'' (x + B uk ω + Real.sqrt (r.toNNReal : ℝ) * w)‖ ∂(gaussianReal 0 1) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _w, C ∂(gaussianReal 0 1) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const C)
                (ae_of_all _ fun w => by dsimp only; rw [Real.norm_eq_abs]; exact (hC _).2.2)
          _ = C := by simp
      have hF2_int : Integrable
          (fun p : Ω × ℝ => G'' (x + B ((uk : ℝ) + p.2).toNNReal p.1))
          ((P.restrict Ek).prod μr) := by
        have hm2 : Measurable (fun p : Ω × ℝ => G'' (x + B ((uk : ℝ) + p.2).toNNReal p.1)) :=
          hG''_cont.measurable.comp (measurable_const.add
            ((measurable_B_uncurry hB_meas hB_cont).comp
              ((measurable_const.add measurable_snd).prodMk measurable_fst)))
        exact Integrable.of_bound hm2.aestronglyMeasurable C
          (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact (hC _).2.2)
      rw [integral_integral_swap hF1_int]
      symm
      rw [integral_integral_swap hF2_int]
      symm
      refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have hadd_nn : ((uk : ℝ) + r).toNNReal = uk + r.toNNReal := by
        ext; simp [Real.coe_toNNReal r hr.1.le, Real.coe_toNNReal ((uk : ℝ) + r) (add_nonneg (NNReal.coe_nonneg uk) hr.1.le)]
      simp_rw [hadd_nn]
      exact (setIntegral_brownian_step hB hB_meas x uk r.toNNReal hEk_f
        hG''_cont.measurable ⟨C, fun z => (hC z).2.2⟩).symm
    have htermL_int : ∀ k ∈ Finset.range (N m), IntegrableOn
        (Set.indicator {ω' | k < σ m ω'}
          (fun ω' => G (x + B ((u₀ + (k : ℝ≥0) * h m) + h m) ω') - G (x + B (u₀ + (k : ℝ≥0) * h m) ω'))) E' P := by
      intro k _
      exact (((Integrable.of_bound
        (hG_cont.measurable.comp (measurable_const.add (hB_meas _))).aestronglyMeasurable
        C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (hC _).1)).sub
        (Integrable.of_bound
          (hG_cont.measurable.comp (measurable_const.add (hB_meas _))).aestronglyMeasurable
          C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (hC _).1))).indicator (hEk_meas k)).integrableOn
    have htermR_int : ∀ k ∈ Finset.range (N m), IntegrableOn
        (Set.indicator {ω' | k < σ m ω'}
          (fun ω' => ∫ r in (0 : ℝ)..(h m : ℝ), G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + r).toNNReal ω'))) E' P := by
      intro k _
      let μr : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (h m : ℝ))
      have hm_inner : Measurable (fun ω =>
          ∫ r in (0 : ℝ)..(h m : ℝ), G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + r).toNNReal ω)) := by
        have : (fun ω => ∫ r in (0 : ℝ)..(h m : ℝ), G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + r).toNNReal ω)) =
            fun ω => ∫ r, G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + r).toNNReal ω) ∂μr :=
          funext fun ω => intervalIntegral.integral_of_le (NNReal.coe_nonneg _)
        rw [this]
        have hm2 : Measurable (fun p : Ω × ℝ => G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + p.2).toNNReal p.1)) :=
          hG''_cont.measurable.comp (measurable_const.add
            ((measurable_B_uncurry hB_meas hB_cont).comp
              ((measurable_const.add measurable_snd).prodMk measurable_fst)))
        exact hm2.stronglyMeasurable.integral_prod_right'.measurable
      refine ((Integrable.of_bound hm_inner.aestronglyMeasurable ((h m : ℝ) * C)
        (ae_of_all _ fun ω => ?_)).indicator (hEk_meas k)).integrableOn
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (h m : ℝ))
        (f := fun r => G'' (x + B (((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ) + r).toNNReal ω))
        (C := C) (fun _ _ => by rw [Real.norm_eq_abs]; exact (hC _).2.2)
      simpa [abs_of_nonneg (NNReal.coe_nonneg (h m)), mul_comm] using h1
    simp_rw [htelL, htelR]
    rw [integral_finsetSum _ htermL_int, integral_finsetSum _ htermR_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [setIntegral_indicator (hEk_meas k), setIntegral_indicator (hEk_meas k)]
    exact hslice k hk
  have hlimL : Tendsto (fun m => ∫ ω in E', (G (x + B (u₀ + (σ m ω : ℝ≥0) * h m) ω) - G (x + B u₀ ω)) ∂P) atTop
      (𝓝 (∫ ω in E', (G (x + B (u₀ + τ ω) ω) - G (x + B u₀ ω)) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * C) ?_ (integrable_const _) ?_ ?_
    · intro m
      have hm_σ : Measurable (fun ω => G (x + B (u₀ + (σ m ω : ℝ≥0) * h m) ω)) := by
        have heq : (fun ω => G (x + B (u₀ + (σ m ω : ℝ≥0) * h m) ω)) =
            fun ω => ∑ k ∈ Finset.range (N m + 1),
              Set.indicator {ω' | σ m ω' = k} (fun ω' => G (x + B (u₀ + (k : ℝ≥0) * h m) ω')) ω := by
          funext ω
          rw [Finset.sum_eq_single (σ m ω)]
          · simp
          · intro k _ hk; exact Set.indicator_of_notMem (by show σ m ω ≠ k; exact hk.symm) _
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hσ_le_N m ω))) hnot
        rw [heq]
        refine Finset.measurable_sum _ fun k _ => ?_
        have hmeq : MeasurableSet {ω | σ m ω = k} := by
          rcases k with _ | k
          · have : {ω | σ m ω = 0} = {ω | τ ω ≤ (0 : ℝ≥0) * h m} := by
              ext ω; simp [← Nat.le_zero, hσ_iff]
            rw [this]; exact browFilt_le hB_meas _ _ (hτ_st _)
          · have : {ω | σ m ω = k + 1} =
                {ω | τ ω ≤ ((k + 1 : ℕ) : ℝ≥0) * h m} \ {ω | τ ω ≤ (k : ℝ≥0) * h m} := by
              ext ω
              change σ m ω = k + 1 ↔ τ ω ≤ ((k + 1 : ℕ) : ℝ≥0) * h m ∧ ¬ (τ ω ≤ (k : ℝ≥0) * h m)
              rw [← hσ_iff m ω (k + 1), ← hσ_iff m ω k]; omega
            rw [this]; exact (browFilt_le hB_meas _ _ (hτ_st _)).diff (browFilt_le hB_meas _ _ (hτ_st _))
        exact (hG_cont.measurable.comp (measurable_const.add (hB_meas _))).indicator hmeq
      exact (hm_σ.sub (hG_cont.measurable.comp (measurable_const.add (hB_meas u₀)))).aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_eq_abs]
      calc |G (x + B (u₀ + (σ m ω : ℝ≥0) * h m) ω) - G (x + B u₀ ω)|
          ≤ |G (x + B (u₀ + (σ m ω : ℝ≥0) * h m) ω)| + |G (x + B u₀ ω)| := abs_sub _ _
        _ ≤ C + C := add_le_add (hC _).1 (hC _).1
        _ = 2 * C := by ring
    · exact ae_of_all _ fun ω =>
        (((hG_cont.comp (continuous_const.add (hB_cont ω))).tendsto (u₀ + τ ω)).comp (hσ_tend ω)).sub_const _
  have hlimR : Tendsto
      (fun m => (1 / 2 : ℝ) * ∫ ω in E',
        (∫ s in (u₀ : ℝ)..((u₀ + (σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) ∂P)
      atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ ω in E', (∫ s in (u₀ : ℝ)..((u₀ + τ ω : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) ∂P)) := by
    refine Tendsto.const_mul (1 / 2 : ℝ)
      (tendsto_integral_of_dominated_convergence (fun _ => (δT : ℝ) * C) ?_ (integrable_const _) ?_ ?_)
    · intro m
      have hm_R : Measurable (fun ω =>
          ∫ s in (u₀ : ℝ)..((u₀ + (σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) := by
        have heq : (fun ω => ∫ s in (u₀ : ℝ)..((u₀ + (σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) =
            fun ω => ∑ k ∈ Finset.range (N m + 1), Set.indicator {ω' | σ m ω' = k}
              (fun ω' => ∫ s in (u₀ : ℝ)..((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω')) ω := by
          funext ω
          rw [Finset.sum_eq_single (σ m ω)]
          · simp
          · intro k _ hk; exact Set.indicator_of_notMem (by show σ m ω ≠ k; exact hk.symm) _
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hσ_le_N m ω))) hnot
        rw [heq]
        refine Finset.measurable_sum _ fun k _ => ?_
        have hmeq : MeasurableSet {ω | σ m ω = k} := by
          rcases k with _ | k
          · have : {ω | σ m ω = 0} = {ω | τ ω ≤ (0 : ℝ≥0) * h m} := by
              ext ω; simp [← Nat.le_zero, hσ_iff]
            rw [this]; exact browFilt_le hB_meas _ _ (hτ_st _)
          · have : {ω | σ m ω = k + 1} =
                {ω | τ ω ≤ ((k + 1 : ℕ) : ℝ≥0) * h m} \ {ω | τ ω ≤ (k : ℝ≥0) * h m} := by
              ext ω
              change σ m ω = k + 1 ↔ τ ω ≤ ((k + 1 : ℕ) : ℝ≥0) * h m ∧ ¬ (τ ω ≤ (k : ℝ≥0) * h m)
              rw [← hσ_iff m ω (k + 1), ← hσ_iff m ω k]; omega
            rw [this]; exact (browFilt_le hB_meas _ _ (hτ_st _)).diff (browFilt_le hB_meas _ _ (hτ_st _))
        let μk : Measure ℝ := volume.restrict (Set.Ioc (u₀ : ℝ) ((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ))
        have hm_int : Measurable (fun ω =>
            ∫ s in (u₀ : ℝ)..((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) := by
          have : (fun ω => ∫ s in (u₀ : ℝ)..((u₀ + (k : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) =
              fun ω => ∫ s, G'' (x + B s.toNNReal ω) ∂μk := funext fun ω =>
            intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr le_self_add)
          rw [this]
          have hm2 : Measurable (fun p : Ω × ℝ => G'' (x + B p.2.toNNReal p.1)) :=
            hG''_cont.measurable.comp (measurable_const.add
              ((measurable_B_uncurry hB_meas hB_cont).comp (measurable_snd.prodMk measurable_fst)))
          exact hm2.stronglyMeasurable.integral_prod_right'.measurable
        exact hm_int.indicator hmeq
      exact hm_R.aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun ω => ?_
      have hle_δ : (((σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ) ≤ (δT : ℝ) := by
        rw [NNReal.coe_le_coe]
        calc (σ m ω : ℝ≥0) * h m ≤ (N m : ℝ≥0) * h m :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hσ_le_N m ω)) bot_le
          _ = δT := hNT m
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (u₀ : ℝ))
        (b := ((u₀ + (σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ)) (C := C)
        (f := fun s => G'' (x + B s.toNNReal ω)) (fun _ _ => by rw [Real.norm_eq_abs]; exact (hC _).2.2)
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)] at h1
      calc ‖∫ s in (u₀ : ℝ)..((u₀ + (σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)‖
          ≤ C * (((σ m ω : ℝ≥0) * h m : ℝ≥0) : ℝ) := h1
        _ ≤ C * (δT : ℝ) := mul_le_mul_of_nonneg_left hle_δ hC_nn
        _ = (δT : ℝ) * C := mul_comm _ _
    · refine ae_of_all _ fun ω => ?_
      have hcont_s : Continuous (fun s : ℝ => G'' (x + B s.toNNReal ω)) :=
        hG''_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
      have hprim : Continuous (fun u : ℝ => ∫ s in (u₀ : ℝ)..u, G'' (x + B s.toNNReal ω)) :=
        intervalIntegral.continuous_primitive (fun a b => hcont_s.intervalIntegrable (μ := volume) a b) (u₀ : ℝ)
      exact (hprim.tendsto ((u₀ + τ ω : ℝ≥0) : ℝ)).comp (NNReal.tendsto_coe.mpr (hσ_tend ω))
  simp_rw [hEq_m] at hlimL
  exact tendsto_nhds_unique hlimL hlimR
lemma dynkin_C2_stopped_interval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    {a b x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) {u₀ t : ℝ≥0} (hu₀t : u₀ ≤ t)
    {E : Set Ω} (hE : @MeasurableSet Ω (browFilt B u₀) E)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hg''_cont : Continuous g'') :
    (∫ ω in E, (g (x + B (stoppedExit B x a b t ω) ω) -
        g (x + B (stoppedExit B x a b u₀ ω) ω)) ∂P) =
      (1 / 2 : ℝ) * ∫ ω in E,
        (∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ),
          g'' (x + B s.toNNReal ω)) ∂P := by
  obtain ⟨G, G', G'', hG, hG', hG''_cont, hG_bdd, hG_eq⟩ :=
    exists_C2_bounded_cutoff a b hg hg' hg''_cont
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hLHS_congr : (∫ ω in E, (g (x + B (stoppedExit B x a b t ω) ω) -
        g (x + B (stoppedExit B x a b u₀ ω) ω)) ∂P) =
      ∫ ω in E, (G (x + B (stoppedExit B x a b t ω) ω) -
        G (x + B (stoppedExit B x a b u₀ ω) ω)) ∂P := by
    refine setIntegral_congr_ae (browFilt_le hB_meas u₀ E hE) ?_
    filter_upwards [hB0_ae] with ω hω0 _
    have h0 : a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
    have h1 := exitTime_Icc_of_le hB_cont h0
      (r := stoppedExit B x a b t ω) (by rw [coe_stoppedExit]; exact min_le_right _ _)
    have h2 := exitTime_Icc_of_le hB_cont h0
      (r := stoppedExit B x a b u₀ ω) (by rw [coe_stoppedExit]; exact min_le_right _ _)
    rw [(hG_eq _ h1).1, (hG_eq _ h2).1]
  have hRHS_congr : (∫ ω in E,
        (∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ),
          g'' (x + B s.toNNReal ω)) ∂P) =
      ∫ ω in E,
        (∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ),
          G'' (x + B s.toNNReal ω)) ∂P := by
    refine setIntegral_congr_ae (browFilt_le hB_meas u₀ E hE) ?_
    filter_upwards [hB0_ae] with ω hω0 _
    have hle_st : stoppedExit B x a b u₀ ω ≤ stoppedExit B x a b t ω := by
      rw [← ENNReal.coe_le_coe, coe_stoppedExit, coe_stoppedExit]
      exact min_le_min_right _ (ENNReal.coe_le_coe.mpr hu₀t)
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hle_st)] at hs
    have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1
    have hs_le : (s.toNNReal : ℝ≥0∞) ≤ exitTime B x a b ω := by
      have h1 : s.toNNReal ≤ stoppedExit B x a b t ω := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]; exact hs.2
      exact le_trans (ENNReal.coe_le_coe.mpr h1) (by rw [coe_stoppedExit]; exact min_le_right _ _)
    exact (hG_eq _ (exitTime_Icc_of_le hB_cont (by simp [hω0, hxa, hxb]) hs_le)).2.2.symm
  rw [hLHS_congr, hRHS_congr]
  let E' : Set Ω := E ∩ ({ω | exitTime B x a b ω ≤ (u₀ : ℝ≥0∞)} : Set Ω)ᶜ
  have hE'_f : @MeasurableSet Ω (browFilt B u₀) E' :=
    hE.inter (measurableSet_exitTime_le hB_cont x a b u₀).compl
  have hE'_meas : MeasurableSet E' := browFilt_le hB_meas u₀ E' hE'_f
  have hE_meas : MeasurableSet E := browFilt_le hB_meas u₀ E hE
  have hsame_on_exit : ∀ ω, exitTime B x a b ω ≤ (u₀ : ℝ≥0∞) →
      stoppedExit B x a b t ω = stoppedExit B x a b u₀ ω := fun ω hle => by
    apply ENNReal.coe_injective
    rw [coe_stoppedExit, coe_stoppedExit, min_eq_right hle,
      min_eq_right (le_trans hle (ENNReal.coe_le_coe.mpr hu₀t))]
  have hL_restrict : (∫ ω in E, (G (x + B (stoppedExit B x a b t ω) ω) -
        G (x + B (stoppedExit B x a b u₀ ω) ω)) ∂P) =
      ∫ ω in E', (G (x + B (stoppedExit B x a b t ω) ω) -
        G (x + B (stoppedExit B x a b u₀ ω) ω)) ∂P := by
    rw [← integral_indicator hE_meas, ← integral_indicator hE'_meas]
    congr 1; funext ω
    by_cases h1 : ω ∈ E
    · by_cases h2 : exitTime B x a b ω ≤ (u₀ : ℝ≥0∞)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun hm => hm.2 h2), hsame_on_exit ω h2, sub_self]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show ω ∈ E' from ⟨h1, h2⟩)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun hm => h1 hm.1)]
  have hR_restrict : (∫ ω in E,
        (∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ),
          G'' (x + B s.toNNReal ω)) ∂P) =
      ∫ ω in E',
        (∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ),
          G'' (x + B s.toNNReal ω)) ∂P := by
    rw [← integral_indicator hE_meas, ← integral_indicator hE'_meas]
    congr 1; funext ω
    by_cases h1 : ω ∈ E
    · by_cases h2 : exitTime B x a b ω ≤ (u₀ : ℝ≥0∞)
      · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun hm => hm.2 h2), hsame_on_exit ω h2, intervalIntegral.integral_same]
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show ω ∈ E' from ⟨h1, h2⟩)]
    · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (fun hm => h1 hm.1)]
  rw [hL_restrict, hR_restrict]
  let τ : Ω → ℝ≥0 := fun ω => stoppedExit B x a b t ω - u₀
  have hτ_on_E' : ∀ ω ∈ E', u₀ + τ ω = stoppedExit B x a b t ω ∧ stoppedExit B x a b u₀ ω = u₀ := by
    intro ω hω
    have hgt : (u₀ : ℝ≥0∞) < exitTime B x a b ω := lt_of_not_ge hω.2
    have hst_u₀ : stoppedExit B x a b u₀ ω = u₀ := by
      apply ENNReal.coe_injective; rw [coe_stoppedExit, min_eq_left hgt.le]
    have hge_u₀ : u₀ ≤ stoppedExit B x a b t ω := by
      rw [← ENNReal.coe_le_coe, coe_stoppedExit]
      exact le_min (ENNReal.coe_le_coe.mpr hu₀t) hgt.le
    exact ⟨add_tsub_cancel_of_le hge_u₀, hst_u₀⟩
  have hL_eq_E' : (∫ ω in E', (G (x + B (stoppedExit B x a b t ω) ω) -
        G (x + B (stoppedExit B x a b u₀ ω) ω)) ∂P) =
      ∫ ω in E', (G (x + B (u₀ + τ ω) ω) - G (x + B u₀ ω)) ∂P :=
    setIntegral_congr_fun hE'_meas fun ω hω => by obtain ⟨h1, h2⟩ := hτ_on_E' ω hω; rw [h1, h2]
  have hR_eq_E' : (∫ ω in E',
        (∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ), G'' (x + B s.toNNReal ω)) ∂P) =
      ∫ ω in E', (∫ s in (u₀ : ℝ)..((u₀ + τ ω : ℝ≥0) : ℝ), G'' (x + B s.toNNReal ω)) ∂P :=
    setIntegral_congr_fun hE'_meas fun ω hω => by obtain ⟨h1, h2⟩ := hτ_on_E' ω hω; rw [h1, h2]
  rw [hL_eq_E', hR_eq_E']
  refine dynkin_C2_bounded_core hB hB_meas hB_cont x u₀ (t - u₀) hE'_f
    (fun ω => tsub_le_tsub_right (stoppedExit_le B x a b t ω) u₀)
    (fun r => by
      have : {ω | τ ω ≤ r} = {ω | stoppedExit B x a b t ω ≤ u₀ + r} := by
        ext ω; change τ ω ≤ r ↔ stoppedExit B x a b t ω ≤ u₀ + r; exact tsub_le_iff_left
      rw [this]; exact measurableSet_stoppedExit_le hB_cont x a b t (u₀ + r))
    hG hG' hG''_cont hG_bdd
lemma dynkin_C2_at_stopping_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    {a b x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) (M : ℝ≥0)
    {τ : Ω → ℝ≥0} (hτM : ∀ ω, τ ω ≤ M)
    (hτ_st : ∀ u : ℝ≥0, @MeasurableSet Ω (browFilt B u) {ω | τ ω ≤ u})
    (hτ_exit : ∀ ω, (τ ω : ℝ≥0∞) ≤ exitTime B x a b ω)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hg''_cont : Continuous g'') :
    (∫ ω, g (x + B (τ ω) ω) ∂P) - g x =
      (1 / 2 : ℝ) * ∫ ω, (∫ s in (0 : ℝ)..(τ ω : ℝ), g'' (x + B s.toNNReal ω)) ∂P := by
  obtain ⟨G, G', G'', hG, hG', hG''_cont, ⟨C, hC⟩, hG_eq⟩ :=
    exists_C2_bounded_cutoff a b hg hg' hg''_cont
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun z => (hG z).continuousAt
  have hτ_meas : Measurable τ := measurable_of_Iic fun u => browFilt_le hB_meas u _ (hτ_st u)
  have hLHS_congr : (∫ ω, g (x + B (τ ω) ω) ∂P) = ∫ ω, G (x + B (τ ω) ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hB0_ae] with ω hω0
    exact (hG_eq _ (exitTime_Icc_of_le hB_cont (by simp [hω0, hxa, hxb]) (hτ_exit ω))).1.symm
  have hRHS_congr : (∫ ω, (∫ s in (0 : ℝ)..(τ ω : ℝ), g'' (x + B s.toNNReal ω)) ∂P) =
      ∫ ω, (∫ s in (0 : ℝ)..(τ ω : ℝ), G'' (x + B s.toNNReal ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hB0_ae] with ω hω0
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (NNReal.coe_nonneg _)] at hs
    have hs_le : (s.toNNReal : ℝ≥0∞) ≤ exitTime B x a b ω := by
      have h1 : s.toNNReal ≤ τ ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
      exact le_trans (ENNReal.coe_le_coe.mpr h1) (hτ_exit ω)
    exact (hG_eq _ (exitTime_Icc_of_le hB_cont (by simp [hω0, hxa, hxb]) hs_le)).2.2.symm
  rw [hLHS_congr, hRHS_congr, ← (hG_eq x ⟨hxa, hxb⟩).1]
  have hcore := dynkin_C2_bounded_core hB hB_meas hB_cont x 0 M MeasurableSet.univ hτM
    (fun r => by rw [zero_add]; exact hτ_st r) hG hG' hG''_cont ⟨C, hC⟩
  simp only [Measure.restrict_univ, zero_add, NNReal.coe_zero] at hcore
  have hGt_int : Integrable (fun ω => G (x + B (τ ω) ω)) P := by
    have hm : Measurable (fun ω => G (x + B (τ ω) ω)) := by
      simpa [Function.comp_def, Real.toNNReal_coe] using hG_cont.measurable.comp (measurable_const.add
        ((measurable_B_uncurry hB_meas hB_cont).comp
          ((NNReal.continuous_coe.measurable.comp hτ_meas).prodMk measurable_id)))
    exact Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (hC _).1)
  have hG0_int : Integrable (fun ω => G (x + B 0 ω)) P := by
    refine (integrable_const (G x)).congr ?_
    filter_upwards [hB0_ae] with ω hω0; simp [hω0]
  have hGx : (∫ ω, G (x + B 0 ω) ∂P) = G x := by
    have : (fun ω => G (x + B 0 ω)) =ᵐ[P] fun _ => G x := by filter_upwards [hB0_ae] with ω hω0; simp [hω0]
    rw [integral_congr_ae this, integral_const]; simp
  rw [integral_sub hGt_int hG0_int, hGx] at hcore
  exact hcore
lemma dynkin_C2_stopped_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    {a b x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) {u₀ t : ℝ≥0} (hu₀t : u₀ ≤ t)
    {W : Ω → ℝ} (hW_meas : @Measurable Ω ℝ (browFilt B u₀) _ W)
    (hW_bdd : ∀ ω, 0 ≤ W ω ∧ W ω ≤ 1)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hg''_cont : Continuous g'') :
    (∫ ω, W ω * (g (x + B (stoppedExit B x a b t ω) ω) -
        g (x + B (stoppedExit B x a b u₀ ω) ω)) ∂P) =
      (1 / 2 : ℝ) * ∫ ω, W ω *
        (∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ),
          g'' (x + B s.toNNReal ω)) ∂P := by
  obtain ⟨G, G', G'', hG, hG', hG''_cont, ⟨C, hC⟩, hG_eq⟩ :=
    exists_C2_bounded_cutoff a b hg hg' hg''_cont
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0).1
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun z => (hG z).continuousAt
  have hL_congr : (∫ ω, W ω * (g (x + B (stoppedExit B x a b t ω) ω) -
        g (x + B (stoppedExit B x a b u₀ ω) ω)) ∂P) =
      ∫ ω, W ω * (G (x + B (stoppedExit B x a b t ω) ω) -
        G (x + B (stoppedExit B x a b u₀ ω) ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hB0_ae] with ω hω0
    have h0 : a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
    have h1 := exitTime_Icc_of_le hB_cont h0
      (r := stoppedExit B x a b t ω) (by rw [coe_stoppedExit]; exact min_le_right _ _)
    have h2 := exitTime_Icc_of_le hB_cont h0
      (r := stoppedExit B x a b u₀ ω) (by rw [coe_stoppedExit]; exact min_le_right _ _)
    rw [(hG_eq _ h1).1, (hG_eq _ h2).1]
  have hR_congr : (∫ ω, W ω * (∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ),
        g'' (x + B s.toNNReal ω)) ∂P) =
      ∫ ω, W ω * (∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ),
        G'' (x + B s.toNNReal ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hB0_ae] with ω hω0
    congr 1
    have hle_st : stoppedExit B x a b u₀ ω ≤ stoppedExit B x a b t ω := by
      rw [← ENNReal.coe_le_coe, coe_stoppedExit, coe_stoppedExit]
      exact min_le_min_right _ (ENNReal.coe_le_coe.mpr hu₀t)
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hle_st)] at hs
    have hs_le : (s.toNNReal : ℝ≥0∞) ≤ exitTime B x a b ω := by
      have h1 : s.toNNReal ≤ stoppedExit B x a b t ω := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s (le_trans (NNReal.coe_nonneg _) hs.1)]; exact hs.2
      exact le_trans (ENNReal.coe_le_coe.mpr h1) (by rw [coe_stoppedExit]; exact min_le_right _ _)
    exact (hG_eq _ (exitTime_Icc_of_le hB_cont (by simp [hω0, hxa, hxb]) hs_le)).2.2.symm
  rw [hL_congr, hR_congr]
  let L : Ω → ℝ := fun ω => G (x + B (stoppedExit B x a b t ω) ω) - G (x + B (stoppedExit B x a b u₀ ω) ω)
  let R : Ω → ℝ := fun ω => ∫ s in (stoppedExit B x a b u₀ ω : ℝ)..(stoppedExit B x a b t ω : ℝ), G'' (x + B s.toNNReal ω)
  have hL_meas : Measurable L := by
    have h1 : Measurable (fun ω => G (x + B (stoppedExit B x a b t ω) ω)) := by
      simpa [Function.comp_def, Real.toNNReal_coe] using hG_cont.measurable.comp (measurable_const.add
        ((measurable_B_uncurry hB_meas hB_cont).comp
          ((NNReal.continuous_coe.measurable.comp (measurable_stoppedExit hB_meas hB_cont x a b t)).prodMk measurable_id)))
    have h2 : Measurable (fun ω => G (x + B (stoppedExit B x a b u₀ ω) ω)) := by
      simpa [Function.comp_def, Real.toNNReal_coe] using hG_cont.measurable.comp (measurable_const.add
        ((measurable_B_uncurry hB_meas hB_cont).comp
          ((NNReal.continuous_coe.measurable.comp (measurable_stoppedExit hB_meas hB_cont x a b u₀)).prodMk measurable_id)))
    exact h1.sub h2
  have hL_bdd : ∀ ω, |L ω| ≤ 2 * C := fun ω => by
    calc |L ω| ≤ |G (x + B (stoppedExit B x a b t ω) ω)| + |G (x + B (stoppedExit B x a b u₀ ω) ω)| := abs_sub _ _
      _ ≤ C + C := add_le_add (hC _).1 (hC _).1
      _ = 2 * C := by ring
  have hR_meas : Measurable R := by
    let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (stoppedExit B x a b u₀ p.2 : ℝ) (stoppedExit B x a b t p.2 : ℝ)}
    have hS_m : MeasurableSet S :=
      (measurableSet_lt (NNReal.continuous_coe.measurable.comp
          ((measurable_stoppedExit hB_meas hB_cont x a b u₀).comp measurable_snd)) measurable_fst).inter
        (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
          ((measurable_stoppedExit hB_meas hB_cont x a b t).comp measurable_snd)))
    have hrew : R = fun ω => ∫ s, Set.indicator S (fun p => G'' (x + B p.1.toNNReal p.2)) (s, ω) ∂volume := by
      funext ω
      have hle_st : stoppedExit B x a b u₀ ω ≤ stoppedExit B x a b t ω := by
        rw [← ENNReal.coe_le_coe, coe_stoppedExit, coe_stoppedExit]
        exact min_le_min_right _ (ENNReal.coe_le_coe.mpr hu₀t)
      dsimp only [R]
      rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hle_st), ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      dsimp only
      by_cases hs : s ∈ Set.Ioc (stoppedExit B x a b u₀ ω : ℝ) (stoppedExit B x a b t ω : ℝ)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
    rw [hrew]
    have hm2 : Measurable (fun p : ℝ × Ω => G'' (x + B p.1.toNNReal p.2)) :=
      hG''_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))
    exact (hm2.indicator hS_m).stronglyMeasurable.integral_prod_left'.measurable
  have hR_bdd : ∀ ω, |R ω| ≤ (t : ℝ) * C := fun ω => by
    have hle_st : stoppedExit B x a b u₀ ω ≤ stoppedExit B x a b t ω := by
      rw [← ENNReal.coe_le_coe, coe_stoppedExit, coe_stoppedExit]
      exact min_le_min_right _ (ENNReal.coe_le_coe.mpr hu₀t)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (stoppedExit B x a b u₀ ω : ℝ)) (b := (stoppedExit B x a b t ω : ℝ)) (C := C)
      (f := fun s => G'' (x + B s.toNNReal ω)) (fun _ _ => by rw [Real.norm_eq_abs]; exact (hC _).2.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hle_st))] at h1
    have hdiff : (stoppedExit B x a b t ω : ℝ) - (stoppedExit B x a b u₀ ω : ℝ) ≤ (t : ℝ) := by
      have h1' : (stoppedExit B x a b t ω : ℝ) ≤ (t : ℝ) := by exact_mod_cast stoppedExit_le B x a b t ω
      linarith [NNReal.coe_nonneg (stoppedExit B x a b u₀ ω)]
    calc |R ω| ≤ C * ((stoppedExit B x a b t ω : ℝ) - (stoppedExit B x a b u₀ ω : ℝ)) := h1
      _ ≤ C * (t : ℝ) := mul_le_mul_of_nonneg_left hdiff hC_nn
      _ = (t : ℝ) * C := mul_comm _ _
  let Wn : ℕ → Ω → ℝ := fun n ω => (⌊(2 : ℝ) ^ n * W ω⌋₊ : ℝ) / (2 : ℝ) ^ n
  have hWn_eq : ∀ n, (∫ ω, Wn n ω * L ω ∂P) = (1 / 2 : ℝ) * ∫ ω, Wn n ω * R ω ∂P := by
    intro n
    have hsum : ∀ (F : Ω → ℝ) (ω : Ω), Wn n ω * F ω =
        ∑ j ∈ Finset.range (2 ^ n + 1),
          ((j : ℝ) / (2 : ℝ) ^ n) * Set.indicator {ω' | ⌊(2 : ℝ) ^ n * W ω'⌋₊ = j} F ω := by
      intro F ω
      have hfl_le : ⌊(2 : ℝ) ^ n * W ω⌋₊ ≤ 2 ^ n := by
        have h1 : (2 : ℝ) ^ n * W ω ≤ (2 : ℝ) ^ n := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n, (hW_bdd ω).2]
        exact Nat.floor_le_of_le (by exact_mod_cast h1)
      rw [Finset.sum_eq_single ⌊(2 : ℝ) ^ n * W ω⌋₊]
      · simp [Wn]
      · intro j _ hj; rw [Set.indicator_of_notMem (by show ⌊(2 : ℝ) ^ n * W ω⌋₊ ≠ j; exact hj.symm), mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hfl_le)) hnot
    have hEj_f : ∀ j : ℕ, @MeasurableSet Ω (browFilt B u₀) {ω' | ⌊(2 : ℝ) ^ n * W ω'⌋₊ = j} := fun j => by
      have hm_fl : @Measurable Ω ℕ (browFilt B u₀) _ (fun ω => ⌊(2 : ℝ) ^ n * W ω⌋₊) :=
        Nat.measurable_floor.comp (measurable_const.mul hW_meas)
      exact hm_fl (measurableSet_singleton j)
    have hEj_m : ∀ j : ℕ, MeasurableSet {ω' | ⌊(2 : ℝ) ^ n * W ω'⌋₊ = j} :=
      fun j => browFilt_le hB_meas u₀ _ (hEj_f j)
    have hL_int : Integrable L P := Integrable.of_bound hL_meas.aestronglyMeasurable (2 * C)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hL_bdd ω)
    have hR_int : Integrable R P := Integrable.of_bound hR_meas.aestronglyMeasurable ((t : ℝ) * C)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hR_bdd ω)
    simp_rw [hsum L, hsum R]
    rw [integral_finsetSum _ (fun j _ => (hL_int.indicator (hEj_m j)).const_mul _),
        integral_finsetSum _ (fun j _ => (hR_int.indicator (hEj_m j)).const_mul _),
        Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_indicator (hEj_m j), integral_indicator (hEj_m j)]
    have hdyn := dynkin_C2_stopped_interval hB hB_meas hB_cont hxa hxb hu₀t (hEj_f j) hG hG' hG''_cont
    dsimp only [L, R]
    rw [hdyn]; ring
  have hWn_meas : ∀ n, Measurable (Wn n) := fun n =>
    (measurable_from_top.comp
      (Nat.measurable_floor.comp (measurable_const.mul (hW_meas.mono (browFilt_le hB_meas u₀) le_rfl)))).div_const _
  have hWn_bdd : ∀ n ω, |Wn n ω| ≤ 1 := fun n ω => by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) h2pos.le), div_le_one h2pos]
    exact le_trans (Nat.floor_le (mul_nonneg h2pos.le (hW_bdd ω).1))
      (by nlinarith [(hW_bdd ω).2])
  have hWn_tend : ∀ ω, Tendsto (fun n => Wn n ω) atTop (𝓝 (W ω)) := by
    intro ω
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))) ε hε
    refine ⟨N0, fun n hn => ?_⟩
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hfl1 := Nat.floor_le (mul_nonneg h2pos.le (hW_bdd ω).1)
    have hfl2 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * W ω)
    have hd : |Wn n ω - W ω| ≤ (1 / 2 : ℝ) ^ n := by
      rw [abs_le]
      have h1 : Wn n ω ≤ W ω := (div_le_iff₀ h2pos).mpr (by linarith)
      have h2 : W ω - (1 / 2 : ℝ) ^ n < Wn n ω := by
        dsimp only [Wn]; rw [lt_div_iff₀ h2pos, sub_mul, one_div, inv_pow, inv_mul_cancel₀ h2pos.ne']; linarith
      exact ⟨by linarith, by linarith⟩
    have hN' := hN0 n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    rw [Real.dist_eq]; exact lt_of_le_of_lt hd hN'
  have hlimL : Tendsto (fun n => ∫ ω, Wn n ω * L ω ∂P) atTop (𝓝 (∫ ω, W ω * L ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2 * C)
      (fun n => ((hWn_meas n).mul hL_meas).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |Wn n ω| * |L ω| ≤ 1 * (2 * C) := mul_le_mul (hWn_bdd n ω) (hL_bdd ω) (abs_nonneg _) zero_le_one
          _ = 2 * C := one_mul _)
      (ae_of_all _ fun ω => (hWn_tend ω).mul_const (L ω))
  have hlimR : Tendsto (fun n => (1 / 2 : ℝ) * ∫ ω, Wn n ω * R ω ∂P) atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ ω, W ω * R ω ∂P)) := by
    refine Tendsto.const_mul (1 / 2 : ℝ)
      (tendsto_integral_of_dominated_convergence (fun _ => (t : ℝ) * C)
        (fun n => ((hWn_meas n).mul hR_meas).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |Wn n ω| * |R ω| ≤ 1 * ((t : ℝ) * C) := mul_le_mul (hWn_bdd n ω) (hR_bdd ω) (abs_nonneg _) zero_le_one
            _ = (t : ℝ) * C := one_mul _)
        (ae_of_all _ fun ω => (hWn_tend ω).mul_const (R ω)))
  simp_rw [hWn_eq] at hlimL
  exact tendsto_nhds_unique hlimL hlimR
lemma dynkin_C2_stopped {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    {a b x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) (t : ℝ≥0)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hg''_cont : Continuous g'') :
    (∫ ω, g (x + B (stoppedExit B x a b t ω) ω) ∂P) - g x =
      (1 / 2 : ℝ) * ∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b t ω : ℝ), g'' (x + B s.toNNReal ω)) ∂P :=
  dynkin_C2_at_stopping_time hB hB_meas hB_cont hxa hxb t
    (stoppedExit_le B x a b t) (measurableSet_stoppedExit_le hB_cont x a b t)
    (fun ω => by rw [coe_stoppedExit]; exact min_le_right _ _) hg hg' hg''_cont
lemma lintegral_exitTime_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    {a b x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    (∫⁻ ω, exitTime B x a b ω ∂P) ≤ ENNReal.ofReal ((x - a) * (b - x)) := by
  let g : ℝ → ℝ := fun y => (y - a) * (b - y)
  let g' : ℝ → ℝ := fun y => a + b - 2 * y
  let g'' : ℝ → ℝ := fun _ => -2
  have hg : ∀ y, HasDerivAt g (g' y) y := fun y => by
    have h1 : HasDerivAt (fun z : ℝ => z - a) 1 y := (hasDerivAt_id y).sub_const a
    have h2 : HasDerivAt (fun z : ℝ => b - z) (-1) y := (hasDerivAt_id y).const_sub b
    exact (h1.mul h2).congr_deriv (by dsimp only [g']; ring)
  have hg' : ∀ y, HasDerivAt g' (g'' y) y := fun y => by
    have h1 : HasDerivAt (fun z : ℝ => 2 * z) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
    exact h1.const_sub (a + b)
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hstep : ∀ n : ℕ, (∫⁻ ω, (stoppedExit B x a b (n : ℝ≥0) ω : ℝ≥0∞) ∂P) ≤
      ENNReal.ofReal ((x - a) * (b - x)) := by
    intro n
    have hdyn := dynkin_C2_stopped hB hB_meas hB_cont hxa hxb (n : ℝ≥0) hg hg' continuous_const
    have hRHS : (1 / 2 : ℝ) * ∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), (-2 : ℝ)) ∂P =
        -(∫ ω, (stoppedExit B x a b (n : ℝ≥0) ω : ℝ) ∂P) := by
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      rw [show (fun ω => (stoppedExit B x a b (n : ℝ≥0) ω : ℝ) * (-2 : ℝ)) =
            fun ω => (-2 : ℝ) * (stoppedExit B x a b (n : ℝ≥0) ω : ℝ) by funext ω; ring,
          integral_const_mul]
      ring
    have hdyn' : (∫ ω, (stoppedExit B x a b (n : ℝ≥0) ω : ℝ) ∂P) =
        g x - ∫ ω, g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) ∂P := by
      change (∫ ω, g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) ∂P) - g x =
        (1 / 2 : ℝ) * ∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), (-2 : ℝ)) ∂P at hdyn
      rw [hRHS] at hdyn; linarith
    have hg_nn : 0 ≤ ∫ ω, g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) ∂P := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hB0_ae] with ω hω0
      have h0 : a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
      have hIcc := exitTime_Icc_of_le hB_cont h0
        (r := stoppedExit B x a b (n : ℝ≥0) ω) (by rw [coe_stoppedExit]; exact min_le_right _ _)
      exact mul_nonneg (sub_nonneg.mpr hIcc.1) (sub_nonneg.mpr hIcc.2)
    have hreal_le : (∫ ω, (stoppedExit B x a b (n : ℝ≥0) ω : ℝ) ∂P) ≤ (x - a) * (b - x) := by
      dsimp only [g] at hdyn'; linarith
    have hint_n : Integrable (fun ω => (stoppedExit B x a b (n : ℝ≥0) ω : ℝ)) P :=
      Integrable.of_bound
        (NNReal.continuous_coe.measurable.comp (measurable_stoppedExit hB_meas hB_cont x a b n)).aestronglyMeasurable
        (n : ℝ) (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
          exact_mod_cast stoppedExit_le B x a b n ω)
    have hl_eq : (∫⁻ ω, (stoppedExit B x a b (n : ℝ≥0) ω : ℝ≥0∞) ∂P) =
        ENNReal.ofReal (∫ ω, (stoppedExit B x a b (n : ℝ≥0) ω : ℝ) ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
      congr 1; funext ω; exact (ENNReal.ofReal_coe_nnreal).symm
    rw [hl_eq]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hsup : ∀ ω, exitTime B x a b ω = ⨆ n : ℕ, (stoppedExit B x a b (n : ℝ≥0) ω : ℝ≥0∞) := by
    intro ω
    simp_rw [coe_stoppedExit]
    apply le_antisymm
    · by_cases hfin : exitTime B x a b ω = ∞
      · rw [hfin]
        simp only [min_eq_left le_top, ENNReal.coe_natCast, ENNReal.iSup_natCast]
        exact le_rfl
      · let r : ℝ≥0 := (exitTime B x a b ω).toNNReal
        have hr_eq : exitTime B x a b ω = (r : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin).symm
        let n0 : ℕ := Nat.ceil (r : ℝ)
        have hle : (r : ℝ≥0∞) ≤ ((n0 : ℝ≥0) : ℝ≥0∞) :=
          ENNReal.coe_le_coe.mpr (by exact_mod_cast Nat.le_ceil (r : ℝ))
        calc exitTime B x a b ω = min ((n0 : ℝ≥0) : ℝ≥0∞) (exitTime B x a b ω) := by
              rw [hr_eq, min_eq_right hle]
          _ ≤ ⨆ n : ℕ, min ((n : ℝ≥0) : ℝ≥0∞) (exitTime B x a b ω) :=
              le_iSup (fun n : ℕ => min ((n : ℝ≥0) : ℝ≥0∞) (exitTime B x a b ω)) n0
    · exact iSup_le fun n => min_le_right _ _
  have hmono : Monotone (fun n : ℕ => fun ω => (stoppedExit B x a b (n : ℝ≥0) ω : ℝ≥0∞)) := by
    intro m n hmn ω
    simp only [coe_stoppedExit]
    exact min_le_min_right _ (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hmn))
  have hmeas_n : ∀ n : ℕ, Measurable (fun ω => (stoppedExit B x a b (n : ℝ≥0) ω : ℝ≥0∞)) :=
    fun n => ENNReal.continuous_coe.measurable.comp (measurable_stoppedExit hB_meas hB_cont x a b n)
  calc (∫⁻ ω, exitTime B x a b ω ∂P)
      = ∫⁻ ω, ⨆ n : ℕ, (stoppedExit B x a b (n : ℝ≥0) ω : ℝ≥0∞) ∂P := by simp_rw [hsup]
    _ = ⨆ n : ℕ, ∫⁻ ω, (stoppedExit B x a b (n : ℝ≥0) ω : ℝ≥0∞) ∂P := lintegral_iSup hmeas_n hmono
    _ ≤ ENNReal.ofReal ((x - a) * (b - x)) := iSup_le hstep
lemma exitTime_lt_top_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    {a b x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    ∀ᵐ ω ∂P, exitTime B x a b ω < ∞ := by
  have hlt : (∫⁻ ω, exitTime B x a b ω ∂P) < ∞ :=
    lt_of_le_of_lt (lintegral_exitTime_le hB hB_meas hB_cont hxa hxb) ENNReal.ofReal_lt_top
  exact ae_lt_top (measurable_exitTime hB_meas hB_cont x a b) hlt.ne
def greenFunc (a b x y : ℝ) : ℝ :=
  if y ∈ Set.Icc a b then 2 * (min x y - a) * (b - max x y) / (b - a) else 0
lemma greenFunc_nonneg {a b x : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b) (y : ℝ) :
    0 ≤ greenFunc a b x y := by
  dsimp only [greenFunc]
  split_ifs with hy
  · have h1 : 0 ≤ min x y - a := sub_nonneg.mpr (le_min hxa hy.1)
    have h2 : 0 ≤ b - max x y := sub_nonneg.mpr (max_le hxb hy.2)
    have h3 : 0 < b - a := sub_pos.mpr hab
    positivity
  · exact le_rfl
lemma greenFunc_le {a b x : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b) (y : ℝ) :
    greenFunc a b x y ≤ 2 * (b - a) := by
  dsimp only [greenFunc]
  have hba : 0 < b - a := sub_pos.mpr hab
  split_ifs with hy
  · have h1 : min x y - a ≤ b - a := by linarith [min_le_left x y]
    have h2 : b - max x y ≤ b - a := by linarith [le_max_left x y]
    have h1' : 0 ≤ min x y - a := sub_nonneg.mpr (le_min hxa hy.1)
    have h2' : 0 ≤ b - max x y := sub_nonneg.mpr (max_le hxb hy.2)
    rw [div_le_iff₀ hba]
    nlinarith
  · linarith
lemma measurable_greenFunc (a b x : ℝ) : Measurable (greenFunc a b x) := by
  change Measurable (fun y => if y ∈ Set.Icc a b then 2 * (min x y - a) * (b - max x y) / (b - a) else 0)
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  exact ((measurable_const.mul ((measurable_const.min measurable_id).sub measurable_const)).mul
    (measurable_const.sub (measurable_const.max measurable_id))).div_const _
private lemma occupation_measure_continuous_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    {a b x : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b)
    {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_nn : ∀ y, 0 ≤ h y) :
    (∫⁻ ω, (∫⁻ s in Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ),
        ENNReal.ofReal (h (x + B s.toNNReal ω))) ∂P) =
      ∫⁻ y in Set.Icc a b, ENNReal.ofReal (greenFunc a b x y) * ENNReal.ofReal (h y) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let I1 : ℝ → ℝ := fun y => ∫ z in a..y, (z - a) * h z
  let I2 : ℝ → ℝ := fun y => ∫ z in y..b, (b - z) * h z
  let g : ℝ → ℝ := fun y => (b - y) / (b - a) * I1 y + (y - a) / (b - a) * I2 y
  let g' : ℝ → ℝ := fun y => -(1 / (b - a)) * I1 y + (1 / (b - a)) * I2 y
  let g'' : ℝ → ℝ := fun y => -h y
  have hc1 : Continuous (fun z : ℝ => (z - a) * h z) := (continuous_id.sub continuous_const).mul hh_cont
  have hc2 : Continuous (fun z : ℝ => (b - z) * h z) := (continuous_const.sub continuous_id).mul hh_cont
  have hI1 : ∀ y, HasDerivAt I1 ((y - a) * h y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable (μ := volume) a y)
      (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt
  have hI2 : ∀ y, HasDerivAt I2 (-((b - y) * h y)) y := fun y =>
    intervalIntegral.integral_hasDerivAt_left (hc2.intervalIntegrable (μ := volume) y b)
      (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt
  have hg : ∀ y, HasDerivAt g (g' y) y := fun y => by
    have ha1 : HasDerivAt (fun s => (b - s) / (b - a)) (-1 / (b - a)) y :=
      (((hasDerivAt_id y).const_sub b).div_const (b - a)).congr_deriv (by ring)
    have ha2 : HasDerivAt (fun s => (s - a) / (b - a)) (1 / (b - a)) y :=
      (((hasDerivAt_id y).sub_const a).div_const (b - a)).congr_deriv (by ring)
    exact ((ha1.mul (hI1 y)).add (ha2.mul (hI2 y))).congr_deriv (by
      dsimp only [g']; field_simp [hba.ne']; ring)
  have hg' : ∀ y, HasDerivAt g' (g'' y) y := fun y => by
    have h1 := ((hI1 y).const_mul (-(1 / (b - a)))).add ((hI2 y).const_mul (1 / (b - a)))
    exact h1.congr_deriv (by dsimp only [g'']; field_simp [hba.ne']; ring)
  have hga : g a = 0 := by simp [g, I1]
  have hgb : g b = 0 := by simp [g, I2]
  have h2gx : 2 * g x = ∫ y in Set.Icc a b, greenFunc a b x y * h y := by
    have hsplit : (∫ y in Set.Icc a b, greenFunc a b x y * h y) =
        (∫ y in a..x, greenFunc a b x y * h y) + ∫ y in x..b, greenFunc a b x y * h y := by
      have hcG : ContinuousOn (fun y => greenFunc a b x y * h y) (Set.Icc a b) := by
        have hEq : Set.EqOn (fun y => greenFunc a b x y * h y)
            (fun y => (2 * (min x y - a) * (b - max x y) / (b - a)) * h y) (Set.Icc a b) :=
          fun y hy => by simp [greenFunc, hy]
        exact (((continuous_const.mul ((continuous_const.min continuous_id).sub continuous_const)).mul
          (continuous_const.sub (continuous_const.max continuous_id))).div_const _ |>.mul hh_cont).continuousOn.congr hEq
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hcG.mono (Set.Icc_subset_Icc_right hxb)).intervalIntegrable_of_Icc (μ := volume) hxa)
        ((hcG.mono (Set.Icc_subset_Icc_left hxa)).intervalIntegrable_of_Icc (μ := volume) hxb)).symm
    rw [hsplit]
    have hL : (∫ y in a..x, greenFunc a b x y * h y) = 2 * ((b - x) / (b - a) * I1 x) := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hxa] at hy
      have hy_ab : y ∈ Set.Icc a b := ⟨hy.1, le_trans hy.2 hxb⟩
      simp only [greenFunc, hy_ab, ↓reduceIte, min_eq_right hy.2, max_eq_left hy.2]
      ring
    have hR : (∫ y in x..b, greenFunc a b x y * h y) = 2 * ((x - a) / (b - a) * I2 x) := by
      rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hxb] at hy
      have hy_ab : y ∈ Set.Icc a b := ⟨le_trans hxa hy.1, hy.2⟩
      simp only [greenFunc, hy_ab, ↓reduceIte, min_eq_left hy.1, max_eq_right hy.1]
      ring
    rw [hL, hR]; dsimp only [g]; ring
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hfin_ae : ∀ᵐ ω ∂P, exitTime B x a b ω < ∞ := exitTime_lt_top_ae hB hB_meas hB_cont hxa hxb
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y => (hg y).continuousAt
  obtain ⟨Cg, hCg⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg_cont.continuousOn
  have hstep_n : ∀ n : ℕ,
      (∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), h (x + B s.toNNReal ω)) ∂P) =
        2 * g x - 2 * ∫ ω, g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) ∂P := by
    intro n
    have hdyn := dynkin_C2_stopped hB hB_meas hB_cont hxa hxb (n : ℝ≥0) hg hg' hh_cont.neg
    have hneg : (∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), (-h (x + B s.toNNReal ω))) ∂P) =
        -(∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), h (x + B s.toNNReal ω)) ∂P) := by
      simp_rw [intervalIntegral.integral_neg, integral_neg]
    change (∫ ω, g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) ∂P) - g x =
      (1 / 2 : ℝ) * ∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), (-h (x + B s.toNNReal ω))) ∂P at hdyn
    rw [hneg] at hdyn
    linarith
  have hlim_bdry : Tendsto (fun n : ℕ => ∫ ω, g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) ∂P) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => max Cg 0) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hm : Measurable (fun ω => g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω)) := by
        simpa [Function.comp_def, Real.toNNReal_coe] using hg_cont.measurable.comp ((measurable_const (a := x)).add
          ((measurable_B_uncurry hB_meas hB_cont).comp
            ((NNReal.continuous_coe.measurable.comp (measurable_stoppedExit hB_meas hB_cont x a b n)).prodMk
              measurable_id)))
      exact hm.aestronglyMeasurable
    · intro n
      filter_upwards [hB0_ae] with ω hω0
      have h0 : a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
      have hIcc := exitTime_Icc_of_le hB_cont h0
        (r := stoppedExit B x a b (n : ℝ≥0) ω) (by rw [coe_stoppedExit]; exact min_le_right _ _)
      exact le_trans (hCg _ hIcc) (le_max_left _ _)
    · filter_upwards [hB0_ae, hfin_ae] with ω hω0 hfin
      have hev : ∀ᶠ n : ℕ in atTop, stoppedExit B x a b (n : ℝ≥0) ω = (exitTime B x a b ω).toNNReal := by
        refine Filter.eventually_atTop.mpr ⟨Nat.ceil ((exitTime B x a b ω).toNNReal : ℝ), fun n hn => ?_⟩
        apply ENNReal.coe_injective
        rw [coe_stoppedExit, ENNReal.coe_toNNReal hfin.ne, min_eq_right]
        calc exitTime B x a b ω = ((exitTime B x a b ω).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin.ne).symm
          _ ≤ ((n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (by exact_mod_cast le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn))
      have hbdry := exitTime_boundary_of_lt_top hB_cont (by simp [hω0, hxa, hxb]) hfin
      have hg0 : g (x + B (exitTime B x a b ω).toNNReal ω) = 0 := by
        rcases hbdry with h1 | h2
        · rw [h1]; exact hga
        · rw [h2]; exact hgb
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn; rw [hn, hg0]
  let F : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ∫⁻ s in Set.Icc (0 : ℝ) (stoppedExit B x a b (n : ℝ≥0) ω : ℝ),
      ENNReal.ofReal (h (x + B s.toNNReal ω))
  have hF_meas : ∀ n, Measurable (F n) := by
    intro n
    have hrew : F n = fun ω => ∫⁻ s,
        Set.indicator {p : ℝ × Ω | p.1 ∈ Set.Icc (0 : ℝ) (stoppedExit B x a b (n : ℝ≥0) p.2 : ℝ)}
          (fun p => ENNReal.ofReal (h (x + B p.1.toNNReal p.2))) (s, ω) ∂volume := by
      funext ω
      dsimp only [F]
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Set.Icc (0 : ℝ) (stoppedExit B x a b (n : ℝ≥0) ω : ℝ)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈
          ({p : ℝ × Ω | p.1 ∈ Set.Icc (0 : ℝ) (stoppedExit B x a b (n : ℝ≥0) p.2 : ℝ)} : Set (ℝ × Ω)) from hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉
          ({p : ℝ × Ω | p.1 ∈ Set.Icc (0 : ℝ) (stoppedExit B x a b (n : ℝ≥0) p.2 : ℝ)} : Set (ℝ × Ω)) from hs)]
    rw [hrew]
    have hset_m : MeasurableSet {p : ℝ × Ω | p.1 ∈ Set.Icc (0 : ℝ) (stoppedExit B x a b (n : ℝ≥0) p.2 : ℝ)} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst
          (NNReal.continuous_coe.measurable.comp ((measurable_stoppedExit hB_meas hB_cont x a b n).comp measurable_snd)))
    have hf_m : Measurable (fun p : ℝ × Ω => ENNReal.ofReal (h (x + B p.1.toNNReal p.2))) :=
      ENNReal.measurable_ofReal.comp (hh_cont.measurable.comp (measurable_const.add
        (measurable_B_uncurry hB_meas hB_cont)))
    exact (hf_m.indicator hset_m).lintegral_prod_left'
  have hF_mono : Monotone F := by
    intro m n hmn ω
    refine lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right ?_) le_rfl) le_rfl
    rw [NNReal.coe_le_coe, ← ENNReal.coe_le_coe, coe_stoppedExit, coe_stoppedExit]
    exact min_le_min_right _ (ENNReal.coe_le_coe.mpr (Nat.cast_le.mpr hmn))
  have hF_eq_ofReal : ∀ n, (∫⁻ ω, F n ω ∂P) =
      ENNReal.ofReal (∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), h (x + B s.toNNReal ω)) ∂P) := by
    intro n
    have hpt : ∀ ω, F n ω = ENNReal.ofReal (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), h (x + B s.toNNReal ω)) := by
      intro ω
      have hcont_s : Continuous (fun s : ℝ => h (x + B s.toNNReal ω)) :=
        hh_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
      rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _),
        ofReal_integral_eq_lintegral_ofReal (hcont_s.integrableOn_Ioc) (ae_of_all _ fun s => hh_nn _),
        MeasureTheory.setLIntegral_congr Ioc_ae_eq_Icc]
    have h_int : Integrable (fun ω => ∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), h (x + B s.toNNReal ω)) P := by
      obtain ⟨Ch, hCh⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hh_cont.continuousOn
      have hm : AEStronglyMeasurable
          (fun ω => ∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), h (x + B s.toNNReal ω)) P := by
        have hEq : (fun ω => ∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), h (x + B s.toNNReal ω)) =
            fun ω => (F n ω).toReal := funext fun ω => by
          rw [hpt ω, ENNReal.toReal_ofReal]
          exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun s _ => hh_nn _
        rw [hEq]
        exact (ENNReal.measurable_toReal.comp (hF_meas n)).aestronglyMeasurable
      refine Integrable.of_bound hm ((n : ℝ) * max Ch 0) ?_
      filter_upwards [hB0_ae] with ω hω0
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := (stoppedExit B x a b (n : ℝ≥0) ω : ℝ)) (C := max Ch 0)
        (f := fun s => h (x + B s.toNNReal ω)) (fun s hs => by
          rw [Set.uIoc_of_le (NNReal.coe_nonneg _)] at hs
          have hs_le : (s.toNNReal : ℝ≥0∞) ≤ exitTime B x a b ω := by
            have h1 : s.toNNReal ≤ stoppedExit B x a b (n : ℝ≥0) ω := by
              rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2
            exact le_trans (ENNReal.coe_le_coe.mpr h1) (by rw [coe_stoppedExit]; exact min_le_right _ _)
          exact le_trans (hCh _ (exitTime_Icc_of_le hB_cont (by simp [hω0, hxa, hxb]) hs_le)) (le_max_left _ _))
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h1
      have hle_n : (stoppedExit B x a b (n : ℝ≥0) ω : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast stoppedExit_le B x a b (n : ℝ≥0) ω
      calc ‖∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ), h (x + B s.toNNReal ω)‖
          ≤ max Ch 0 * (stoppedExit B x a b (n : ℝ≥0) ω : ℝ) := h1
        _ ≤ max Ch 0 * (n : ℝ) := mul_le_mul_of_nonneg_left hle_n (le_max_right _ _)
        _ = (n : ℝ) * max Ch 0 := mul_comm _ _
    rw [ofReal_integral_eq_lintegral_ofReal h_int
      (ae_of_all _ fun ω => intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun s _ => hh_nn _)]
    congr 1; funext ω; exact hpt ω
  have hLHS_eq : (∫⁻ ω, (∫⁻ s in Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ),
        ENNReal.ofReal (h (x + B s.toNNReal ω))) ∂P) = ⨆ n : ℕ, ∫⁻ ω, F n ω ∂P := by
    rw [← lintegral_iSup hF_meas hF_mono]
    refine lintegral_congr_ae ?_
    filter_upwards [hfin_ae] with ω hfin
    let n0 : ℕ := Nat.ceil ((exitTime B x a b ω).toNNReal : ℝ)
    have hstop_eq : ∀ n ≥ n0, stoppedExit B x a b (n : ℝ≥0) ω = (exitTime B x a b ω).toNNReal := fun n hn => by
      apply ENNReal.coe_injective
      rw [coe_stoppedExit, ENNReal.coe_toNNReal hfin.ne, min_eq_right]
      calc exitTime B x a b ω = ((exitTime B x a b ω).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin.ne).symm
        _ ≤ ((n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (by exact_mod_cast le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn))
    apply le_antisymm
    · calc (∫⁻ s in Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ), ENNReal.ofReal (h (x + B s.toNNReal ω)))
          = F n0 ω := by dsimp only [F]; rw [hstop_eq n0 le_rfl]
        _ ≤ ⨆ n : ℕ, F n ω := le_iSup (fun n => F n ω) n0
    · refine iSup_le fun n => lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right ?_) le_rfl) le_rfl
      rw [NNReal.coe_le_coe, ← ENNReal.coe_le_coe, coe_stoppedExit, ENNReal.coe_toNNReal hfin.ne]
      exact min_le_right _ _
  have hRHS_eq : (∫⁻ y in Set.Icc a b, ENNReal.ofReal (greenFunc a b x y) * ENNReal.ofReal (h y)) =
      ENNReal.ofReal (2 * g x) := by
    rw [h2gx]
    have hcG : ContinuousOn (fun y => greenFunc a b x y * h y) (Set.Icc a b) := by
      have hEq : Set.EqOn (fun y => greenFunc a b x y * h y)
          (fun y => (2 * (min x y - a) * (b - max x y) / (b - a)) * h y) (Set.Icc a b) :=
        fun y hy => by simp [greenFunc, hy]
      exact (((continuous_const.mul ((continuous_const.min continuous_id).sub continuous_const)).mul
        (continuous_const.sub (continuous_const.max continuous_id))).div_const _ |>.mul hh_cont).continuousOn.congr hEq
    rw [ofReal_integral_eq_lintegral_ofReal hcG.integrableOn_Icc
      (ae_of_all _ fun y => mul_nonneg (greenFunc_nonneg hab hxa hxb y) (hh_nn y))]
    congr 1; funext y
    exact (ENNReal.ofReal_mul (greenFunc_nonneg hab hxa hxb y)).symm
  rw [hLHS_eq, hRHS_eq]
  have htend_e : Tendsto (fun n : ℕ => ∫⁻ ω, F n ω ∂P) atTop (𝓝 (ENNReal.ofReal (2 * g x))) := by
    simp_rw [hF_eq_ofReal, hstep_n]
    have hlim_real : Tendsto (fun n : ℕ => 2 * g x - 2 * ∫ ω, g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) ∂P)
        atTop (𝓝 (2 * g x)) := by
      simpa using tendsto_const_nhds.sub (hlim_bdry.const_mul 2)
    exact (ENNReal.continuous_ofReal.tendsto _).comp hlim_real
  have hmono_int : Monotone (fun n : ℕ => ∫⁻ ω, F n ω ∂P) := fun m n hmn => lintegral_mono (hF_mono hmn)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_int) htend_e
lemma occupation_measure_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    {a b x : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, (∫⁻ s in Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ), f (x + B s.toNNReal ω)) ∂P) =
      ∫⁻ y in Set.Icc a b, ENNReal.ofReal (greenFunc a b x y) * f y := by
  let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Icc (0 : ℝ) ((exitTime B x a b p.2).toNNReal : ℝ)}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst
        (NNReal.continuous_coe.measurable.comp
          (ENNReal.measurable_toNNReal.comp ((measurable_exitTime hB_meas hB_cont x a b).comp measurable_snd))))
  let ν : Measure (ℝ × Ω) := (volume.prod P).restrict S
  have hν_fin : ν Set.univ < ∞ := by
    rw [Measure.restrict_apply_univ, ← lintegral_indicator_one hS_meas]
    change (∫⁻ a, Set.indicator S (fun _ => (1 : ℝ≥0∞)) a ∂(volume.prod P)) < ∞
    rw [lintegral_prod_symm _ ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS_meas).aemeasurable]
    have hinner : ∀ ω, (∫⁻ s, Set.indicator S (fun _ => (1 : ℝ≥0∞)) (s, ω) ∂volume) =
        ENNReal.ofReal ((exitTime B x a b ω).toNNReal : ℝ) := fun ω => by
      have : (fun s => Set.indicator S (fun _ => (1 : ℝ≥0∞)) (s, ω)) =
          Set.indicator (Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ)) (fun _ => (1 : ℝ≥0∞)) := by
        funext s
        by_cases hs : s ∈ Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ)
        · rw [Set.indicator_of_mem (show (s, ω) ∈ S from hs), Set.indicator_of_mem hs]
        · rw [Set.indicator_of_notMem (show (s, ω) ∉ S from hs), Set.indicator_of_notMem hs]
      rw [this]
      change (∫⁻ s, Set.indicator (Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ)) 1 s ∂volume) =
        ENNReal.ofReal ((exitTime B x a b ω).toNNReal : ℝ)
      rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc, sub_zero]
    simp_rw [hinner]
    have hle : (∫⁻ ω, ENNReal.ofReal ((exitTime B x a b ω).toNNReal : ℝ) ∂P) ≤
        ∫⁻ ω, exitTime B x a b ω ∂P :=
      lintegral_mono fun ω => by rw [ENNReal.ofReal_coe_nnreal]; exact ENNReal.coe_toNNReal_le_self
    exact lt_of_le_of_lt (le_trans hle (lintegral_exitTime_le hB hB_meas hB_cont hxa hxb)) ENNReal.ofReal_lt_top
  have : IsFiniteMeasure ν := ⟨hν_fin⟩
  let Φ : ℝ × Ω → ℝ := fun p => x + B p.1.toNNReal p.2
  have hΦ_meas : Measurable Φ := measurable_const.add (measurable_B_uncurry hB_meas hB_cont)
  let μ₁ : Measure ℝ := ν.map Φ
  let μ₂ : Measure ℝ := (volume.restrict (Set.Icc a b)).withDensity (fun y => ENNReal.ofReal (greenFunc a b x y))
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map ν Φ
  have hμ₂_fin : μ₂ Set.univ < ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc (∫⁻ y in Set.Icc a b, ENNReal.ofReal (greenFunc a b x y))
        ≤ ∫⁻ _y in Set.Icc a b, ENNReal.ofReal (2 * (b - a)) :=
          lintegral_mono fun y => ENNReal.ofReal_le_ofReal (greenFunc_le hab hxa hxb y)
      _ = ENNReal.ofReal (2 * (b - a)) * ENNReal.ofReal (b - a) := by
          rw [setLIntegral_const, Real.volume_Icc]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have : IsFiniteMeasure μ₂ := ⟨hμ₂_fin⟩
  have hμ₁_lint : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ y, g y ∂μ₁) =
        ∫⁻ ω, (∫⁻ s in Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ), g (x + B s.toNNReal ω)) ∂P := by
    intro g hg
    rw [lintegral_map hg hΦ_meas, ← lintegral_indicator hS_meas]
    change (∫⁻ a, Set.indicator S (g ∘ Φ) a ∂(volume.prod P)) = _
    rw [lintegral_prod_symm _ ((hg.comp hΦ_meas).indicator hS_meas).aemeasurable]
    congr 1; funext ω
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ)
    · rw [Set.indicator_of_mem (show (s, ω) ∈ S from hs), Set.indicator_of_mem hs]; rfl
    · rw [Set.indicator_of_notMem (show (s, ω) ∉ S from hs), Set.indicator_of_notMem hs]
  have hμ₂_lint : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      (∫⁻ y, g y ∂μ₂) = ∫⁻ y in Set.Icc a b, ENNReal.ofReal (greenFunc a b x y) * g y := fun g hg =>
    lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp (measurable_greenFunc a b x)) hg
  have hμ_eq : μ₁ = μ₂ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun h => ?_
    let hPos : ℝ → ℝ := fun y => max (h y) 0
    let hNeg : ℝ → ℝ := fun y => max (-h y) 0
    have hhPos_cont : Continuous hPos := h.continuous.max continuous_const
    have hhNeg_cont : Continuous hNeg := h.continuous.neg.max continuous_const
    have hsplit : (h : ℝ → ℝ) = fun y => hPos y - hNeg y := by
      funext y; dsimp only [hPos, hNeg]; rcases le_total (h y) 0 with hle | hge
      · rw [max_eq_right hle, max_eq_left (neg_nonneg.mpr hle)]; ring
      · rw [max_eq_left hge, max_eq_right (neg_nonpos.mpr hge)]; ring
    have hEq_nn : ∀ (k : ℝ → ℝ), Continuous k → (∀ y, 0 ≤ k y) → (∃ M, ∀ y, |k y| ≤ M) →
        (∫ y, k y ∂μ₁) = ∫ y, k y ∂μ₂ := by
      intro k hk_cont hk_nn ⟨M, hM⟩
      have hint1 : Integrable k μ₁ :=
        Integrable.of_bound hk_cont.aestronglyMeasurable M (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM y)
      have hint2 : Integrable k μ₂ :=
        Integrable.of_bound hk_cont.aestronglyMeasurable M (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM y)
      have hl1 : ENNReal.ofReal (∫ y, k y ∂μ₁) = ∫⁻ y, ENNReal.ofReal (k y) ∂μ₁ :=
        ofReal_integral_eq_lintegral_ofReal hint1 (ae_of_all _ hk_nn)
      have hl2 : ENNReal.ofReal (∫ y, k y ∂μ₂) = ∫⁻ y, ENNReal.ofReal (k y) ∂μ₂ :=
        ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ hk_nn)
      have hl_eq : (∫⁻ y, ENNReal.ofReal (k y) ∂μ₁) = ∫⁻ y, ENNReal.ofReal (k y) ∂μ₂ := by
        rw [hμ₁_lint (fun y => ENNReal.ofReal (k y)) (ENNReal.measurable_ofReal.comp hk_cont.measurable),
          hμ₂_lint (fun y => ENNReal.ofReal (k y)) (ENNReal.measurable_ofReal.comp hk_cont.measurable)]
        exact occupation_measure_continuous_nonneg hB hB_meas hB_cont hab hxa hxb hk_cont hk_nn
      have h1_nn : 0 ≤ ∫ y, k y ∂μ₁ := integral_nonneg hk_nn
      have h2_nn : 0 ≤ ∫ y, k y ∂μ₂ := integral_nonneg hk_nn
      exact (ENNReal.ofReal_eq_ofReal_iff h1_nn h2_nn).mp (by rw [hl1, hl2, hl_eq])
    obtain ⟨Mh, hMh⟩ := h.hasCompactSupport.exists_bound_of_continuous h.continuous
    have hMh' : ∀ y, |h y| ≤ max Mh 0 := fun y => le_trans (by simpa [Real.norm_eq_abs] using hMh y) (le_max_left _ _)
    have hPos_bdd' : ∀ y, |hPos y| ≤ max Mh 0 := fun y => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (le_abs_self _) (hMh' y)) (le_max_right _ _)
    have hNeg_bdd' : ∀ y, |hNeg y| ≤ max Mh 0 := fun y => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (neg_le_abs _) (hMh' y)) (le_max_right _ _)
    have hPos_int1 : Integrable hPos μ₁ :=
      Integrable.of_bound hhPos_cont.aestronglyMeasurable (max Mh 0)
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hPos_bdd' y)
    have hNeg_int1 : Integrable hNeg μ₁ :=
      Integrable.of_bound hhNeg_cont.aestronglyMeasurable (max Mh 0)
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hNeg_bdd' y)
    have hPos_int2 : Integrable hPos μ₂ :=
      Integrable.of_bound hhPos_cont.aestronglyMeasurable (max Mh 0)
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hPos_bdd' y)
    have hNeg_int2 : Integrable hNeg μ₂ :=
      Integrable.of_bound hhNeg_cont.aestronglyMeasurable (max Mh 0)
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hNeg_bdd' y)
    rw [show (∫ y, h y ∂μ₁) = ∫ y, (hPos y - hNeg y) ∂μ₁ from by congr 1,
        show (∫ y, h y ∂μ₂) = ∫ y, (hPos y - hNeg y) ∂μ₂ from by congr 1,
        integral_sub hPos_int1 hNeg_int1, integral_sub hPos_int2 hNeg_int2,
        hEq_nn hPos hhPos_cont (fun _ => le_max_right _ _) ⟨max Mh 0, hPos_bdd'⟩,
        hEq_nn hNeg hhNeg_cont (fun _ => le_max_right _ _) ⟨max Mh 0, hNeg_bdd'⟩]
  rw [← hμ₁_lint f hf, ← hμ₂_lint f hf, hμ_eq]
lemma clock_finite_cont_strictMono_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) :
    ∀ᵐ ω ∂P,
      (∀ u : ℝ≥0, clock B σ x ω u < ∞) ∧
      Continuous (fun u : ℝ≥0 => (clock B σ x ω u).toReal) ∧
      StrictMono (fun u : ℝ≥0 => (clock B σ x ω u).toReal) ∧
      clock B σ x ω 0 = 0 := by
  have hm_meas : Measurable (fun y => ENNReal.ofReal ((σ y ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp ((hσ_meas.pow_const 2).inv)
  have hfin_n : ∀ n : ℕ, ∀ᵐ ω ∂P,
      clock B σ x ω (exitTime B x (x - ((n : ℝ) + 1)) (x + ((n : ℝ) + 1)) ω).toNNReal < ∞ := by
    intro n
    let a : ℝ := x - ((n : ℝ) + 1)
    let b : ℝ := x + ((n : ℝ) + 1)
    have hab : a < b := by dsimp only [a, b]; linarith
    have hxa : a ≤ x := by dsimp only [a]; linarith
    have hxb : x ≤ b := by dsimp only [b]; linarith
    have hocc := occupation_measure_eq hB hB_meas hB_cont hab hxa hxb hm_meas
    have hRHS_lt : (∫⁻ y in Set.Icc a b, ENNReal.ofReal (greenFunc a b x y) * ENNReal.ofReal ((σ y ^ 2)⁻¹)) < ∞ := by
      calc (∫⁻ y in Set.Icc a b, ENNReal.ofReal (greenFunc a b x y) * ENNReal.ofReal ((σ y ^ 2)⁻¹))
          ≤ ∫⁻ y in Set.Icc a b, ENNReal.ofReal (2 * (b - a)) * ENNReal.ofReal ((σ y ^ 2)⁻¹) :=
            lintegral_mono fun y => by gcongr; exact greenFunc_le hab hxa hxb y
        _ = ENNReal.ofReal (2 * (b - a)) * ∫⁻ y in Set.Icc a b, ENNReal.ofReal ((σ y ^ 2)⁻¹) :=
            lintegral_const_mul _ hm_meas
        _ < ∞ := by
            refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
            have hint := hσ_loc a b
            have hEq := ofReal_integral_eq_lintegral_ofReal hint
              (ae_of_all _ fun y => inv_nonneg.mpr (sq_nonneg _))
            rw [← hEq]; exact ENNReal.ofReal_lt_top
    have hmeas_clk : Measurable (fun ω => clock B σ x ω (exitTime B x a b ω).toNNReal) := by
      let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Icc (0 : ℝ) ((exitTime B x a b p.2).toNNReal : ℝ)}
      have hS_m : MeasurableSet S :=
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
            (ENNReal.measurable_toNNReal.comp ((measurable_exitTime hB_meas hB_cont x a b).comp measurable_snd))))
      have hrew : (fun ω => clock B σ x ω (exitTime B x a b ω).toNNReal) =
          fun ω => ∫⁻ s, Set.indicator S (fun p => ENNReal.ofReal ((σ (x + B p.1.toNNReal p.2) ^ 2)⁻¹)) (s, ω) ∂volume := by
        funext ω
        dsimp only [clock]
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun s => ?_
        by_cases hs : s ∈ Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ)
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
      rw [hrew]
      exact ((hm_meas.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))).indicator hS_m).lintegral_prod_left'
    have hLHS_lt : (∫⁻ ω, clock B σ x ω (exitTime B x a b ω).toNNReal ∂P) < ∞ := by
      simpa [clock] using hocc.symm ▸ hRHS_lt
    exact ae_lt_top hmeas_clk hLHS_lt.ne
  have hfin_all : ∀ᵐ ω ∂P, ∀ n : ℕ,
      clock B σ x ω (exitTime B x (x - ((n : ℝ) + 1)) (x + ((n : ℝ) + 1)) ω).toNNReal < ∞ ∧
      exitTime B x (x - ((n : ℝ) + 1)) (x + ((n : ℝ) + 1)) ω < ∞ := by
    rw [ae_all_iff]
    intro n
    have h1 := hfin_n n
    have h2 := exitTime_lt_top_ae hB hB_meas hB_cont
      (a := x - ((n : ℝ) + 1)) (b := x + ((n : ℝ) + 1)) (x := x) (by linarith) (by linarith)
    filter_upwards [h1, h2] with ω hω1 hω2 using ⟨hω1, hω2⟩
  filter_upwards [hfin_all] with ω hω
  have hfin_u : ∀ u : ℝ≥0, clock B σ x ω u < ∞ := by
    intro u
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := u)).exists_bound_of_continuousOn
      (hB_cont ω).continuousOn
    let n : ℕ := Nat.ceil (max M 0)
    have hlt_exit : (u : ℝ≥0∞) ≤ exitTime B x (x - ((n : ℝ) + 1)) (x + ((n : ℝ) + 1)) ω := by
      refine le_sInf ?_
      rintro _ ⟨r, rfl, hr⟩
      by_contra hlt
      push Not at hlt
      have hru : r ≤ u := (ENNReal.coe_lt_coe.mp hlt).le
      have hBr : |B r ω| ≤ M := by simpa [Real.norm_eq_abs] using hM r ⟨bot_le, hru⟩
      have hMn : M < (n : ℝ) + 1 := by
        have : M ≤ (n : ℝ) := le_trans (le_max_left M 0) (Nat.le_ceil _)
        linarith
      rcases hr with ha | hb
      · linarith [neg_abs_le (B r ω)]
      · linarith [le_abs_self (B r ω)]
    have hu_le : u ≤ (exitTime B x (x - ((n : ℝ) + 1)) (x + ((n : ℝ) + 1)) ω).toNNReal := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hω n).2.ne]
      exact hlt_exit
    exact lt_of_le_of_lt
      (lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu_le)) le_rfl) le_rfl) (hω n).1
  have h0 : clock B σ x ω 0 = 0 := by
    dsimp only [clock]
    have : Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ) = {0} := by simp
    rw [this]
    exact MeasureTheory.setLIntegral_measure_zero _ _ Real.volume_singleton
  have hf_int_on : ∀ M : ℝ≥0, IntegrableOn (fun s : ℝ => (σ (x + B s.toNNReal ω) ^ 2)⁻¹) (Set.Icc 0 (M : ℝ)) := by
    intro M
    refine ⟨((hσ_meas.comp (measurable_const.add ((hB_cont ω).measurable.comp continuous_real_toNNReal.measurable))).pow_const 2).inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun s => inv_nonneg.mpr (sq_nonneg _))]
    exact hfin_u M
  have htoReal_eq : ∀ u : ℝ≥0, (clock B σ x ω u).toReal =
      ∫ s in (0 : ℝ)..(u : ℝ), (σ (x + B s.toNNReal ω) ^ 2)⁻¹ := by
    intro u
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg u),
      MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc]
    have h1 := ofReal_integral_eq_lintegral_ofReal (hf_int_on u)
      (ae_of_all _ fun s => inv_nonneg.mpr (sq_nonneg _))
    have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (σ (x + B s.toNNReal ω) ^ 2)⁻¹ :=
      setIntegral_nonneg measurableSet_Icc fun s _ => inv_nonneg.mpr (sq_nonneg _)
    calc (clock B σ x ω u).toReal
        = (ENNReal.ofReal (∫ s in Set.Icc (0 : ℝ) (u : ℝ), (σ (x + B s.toNNReal ω) ^ 2)⁻¹)).toReal := by
          dsimp only [clock]; rw [h1]
      _ = ∫ s in Set.Icc (0 : ℝ) (u : ℝ), (σ (x + B s.toNNReal ω) ^ 2)⁻¹ := ENNReal.toReal_ofReal hnn
  have hcont : Continuous (fun u : ℝ≥0 => (clock B σ x ω u).toReal) := by
    have hreal_cont : ContinuousOn (fun r : ℝ => ∫ s in (0 : ℝ)..r, (σ (x + B s.toNNReal ω) ^ 2)⁻¹) (Set.Ici 0) := by
      intro r hr
      let M : ℝ≥0 := (r + 1).toNNReal
      have hM : r + 1 = (M : ℝ) := (Real.coe_toNNReal (r + 1) (by linarith [Set.mem_Ici.mp hr])).symm
      have hint_M : IntegrableOn (fun s : ℝ => (σ (x + B s.toNNReal ω) ^ 2)⁻¹) (Set.uIcc 0 (M : ℝ)) volume := by
        rw [Set.uIcc_of_le (NNReal.coe_nonneg M)]; exact hf_int_on M
      have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint_M
      have hmem : r ∈ Set.uIcc (0 : ℝ) (M : ℝ) := by
        rw [Set.uIcc_of_le (NNReal.coe_nonneg M), ← hM]; exact ⟨hr, by linarith⟩
      refine (hprim r hmem).mono_left ?_
      rw [nhdsWithin_le_iff, mem_nhdsWithin]
      refine ⟨Set.Iio (r + 1), isOpen_Iio, Set.mem_Iio.mpr (lt_add_one r), fun s ⟨hs1, hs2⟩ => ?_⟩
      rw [Set.uIcc_of_le (NNReal.coe_nonneg M), ← hM]
      exact ⟨hs2, hs1.le⟩
    have hcomp : (fun u : ℝ≥0 => (clock B σ x ω u).toReal) =
        (fun r : ℝ => ∫ s in (0 : ℝ)..r, (σ (x + B s.toNNReal ω) ^ 2)⁻¹) ∘ ((↑) : ℝ≥0 → ℝ) :=
      funext htoReal_eq
    rw [hcomp]
    exact hreal_cont.comp_continuous NNReal.continuous_coe fun u => NNReal.coe_nonneg u
  have hstrict : StrictMono (fun u : ℝ≥0 => (clock B σ x ω u).toReal) := by
    intro u v huv
    change (clock B σ x ω u).toReal < (clock B σ x ω v).toReal
    rw [htoReal_eq u, htoReal_eq v]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (((hf_int_on v).mono_set (by
        rw [Set.uIcc_of_le (NNReal.coe_nonneg u)]
        exact Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huv.le))).intervalIntegrable)
      (((hf_int_on v).mono_set (by
        rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr huv.le)]
        exact Set.Icc_subset_Icc_left (NNReal.coe_nonneg u))).intervalIntegrable)
    rw [← hsplit, lt_add_iff_pos_right, intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr huv.le)]
    have hpos : 0 < ∫ s in Set.Ioc (u : ℝ) (v : ℝ), (σ (x + B s.toNNReal ω) ^ 2)⁻¹ := by
      refine setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun s => inv_nonneg.mpr (sq_nonneg _))
        ((hf_int_on v).mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (NNReal.coe_nonneg u)))) |>.mpr ?_
      have hsupp : Function.support (fun s : ℝ => (σ (x + B s.toNNReal ω) ^ 2)⁻¹) = Set.univ := by
        ext s; simp only [Function.mem_support, Set.mem_univ, iff_true]
        exact inv_ne_zero (pow_ne_zero 2 (hσ_ne _))
      rw [hsupp, Set.univ_inter, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (NNReal.coe_lt_coe.mpr huv))
    exact hpos
  exact ⟨hfin_u, hcont, hstrict, h0⟩
end
end M4
namespace M5
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open OMA.S_mo_228950
open M1
open M2
open M3
open M4
noncomputable section
lemma abs_exp_neg_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
  have h := abs_exp_sub_exp_le (M := 0) (u := -u) (v := -v) (neg_nonpos.mpr hu) (neg_nonpos.mpr hv)
  simpa [Real.exp_zero, abs_sub_comm, sub_neg_eq_add, neg_add_eq_sub] using h
lemma abs_exp_neg_sub_one_sub_le {z : ℝ} (hz : 0 ≤ z) :
    |Real.exp (-z) - (1 - z)| ≤ z ^ 2 / 2 := by
  have hlow : 1 - z ≤ Real.exp (-z) := by linarith [Real.add_one_le_exp (-z)]
  have hup : Real.exp (-z) ≤ 1 - z + z ^ 2 / 2 := by
    let f : ℝ → ℝ := fun r => 1 - r + r ^ 2 / 2 - Real.exp (-r)
    have hf_deriv : ∀ r, HasDerivAt f (-1 + r + Real.exp (-r)) r := fun r => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) r := (hasDerivAt_id r).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) r r :=
        ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by norm_num)
      have h3 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-r)) r :=
        ((hasDerivAt_id r).neg.exp).congr_deriv (by simp)
      exact ((h1.add h2).sub h3).congr_deriv (by ring)
    have hf_mono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun r => (hf_deriv r).continuousAt).continuousOn
        (fun r _ => (hf_deriv r).differentiableAt.differentiableWithinAt)
        (fun r _ => by rw [(hf_deriv r).deriv]; linarith [Real.add_one_le_exp (-r)])
    have hf0 : f 0 = 0 := by norm_num [f]
    have hge : 0 ≤ f z := hf0 ▸ hf_mono Set.self_mem_Ici hz hz
    dsimp only [f] at hge; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith
def clockCont {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (m : ℝ → ℝ) (x : ℝ) (ω : Ω) (u : ℝ≥0) : ℝ :=
  ∫ s in (0 : ℝ)..(u : ℝ), m (x + B s.toNNReal ω)
lemma clockCont_nonneg {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {m : ℝ → ℝ}
    (hm_nn : ∀ y, 0 ≤ m y) (x : ℝ) (ω : Ω) (u : ℝ≥0) :
    0 ≤ clockCont B m x ω u :=
  intervalIntegral.integral_nonneg (NNReal.coe_nonneg u) fun _ _ => hm_nn _
lemma clockCont_sub {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {m : ℝ → ℝ}
    (hB_cont : ∀ ω, Continuous (fun t => B t ω)) (hm_cont : Continuous m)
    (x : ℝ) (ω : Ω) (u v : ℝ≥0) :
    clockCont B m x ω v - clockCont B m x ω u =
      ∫ s in (u : ℝ)..(v : ℝ), m (x + B s.toNNReal ω) := by
  have hc : Continuous (fun s : ℝ => m (x + B s.toNNReal ω)) :=
    hm_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 (u : ℝ))
    (hc.intervalIntegrable (μ := volume) (u : ℝ) (v : ℝ))
  dsimp only [clockCont]; linarith
private lemma measurable_clock_aux {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (u : ℝ≥0) (hB_meas : ∀ r ≤ u, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω)) (hσ_meas : Measurable σ) (x : ℝ) :
    Measurable (fun ω => clock B σ x ω u) := by
  have hjoint : Measurable (fun p : ℝ × Ω => B (min p.1.toNNReal u) p.2) := by
    have h1 := measurable_B_uncurry_on_Icc hB_cont u
    have hle : browFilt B u ≤ ‹MeasurableSpace Ω› :=
      (measurable_pi_lambda _ fun r : Set.Iic u => hB_meas r.val r.property).comap_le
    exact h1.mono (sup_le_sup_left (MeasurableSpace.comap_mono hle) _) le_rfl
  have hm_f : Measurable (fun p : ℝ × Ω => ENNReal.ofReal ((σ (x + B (min p.1.toNNReal u) p.2) ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp (((hσ_meas.comp (measurable_const.add hjoint)).pow_const 2).inv)
  have hrew : (fun ω => clock B σ x ω u) =
      fun ω => ∫⁻ s, Set.indicator (Set.Icc (0 : ℝ) (u : ℝ))
        (fun s => ENNReal.ofReal ((σ (x + B (min s.toNNReal u) ω) ^ 2)⁻¹)) s ∂volume := by
    funext ω
    dsimp only [clock]
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Icc (0 : ℝ) (u : ℝ)
    · have hle : s.toNNReal ≤ u := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1]; exact hs.2
      simp [hs, min_eq_left hle]
    · simp [hs]
  rw [hrew]
  have hprod_ind : Measurable (fun p : ℝ × Ω =>
      Set.indicator (Set.Icc (0 : ℝ) (u : ℝ) ×ˢ (Set.univ : Set Ω))
        (fun p => ENNReal.ofReal ((σ (x + B (min p.1.toNNReal u) p.2) ^ 2)⁻¹)) p) :=
    hm_f.indicator (measurableSet_Icc.prod MeasurableSet.univ)
  have hrew2 : (fun ω => ∫⁻ s, Set.indicator (Set.Icc (0 : ℝ) (u : ℝ))
        (fun s => ENNReal.ofReal ((σ (x + B (min s.toNNReal u) ω) ^ 2)⁻¹)) s ∂volume) =
      fun ω => ∫⁻ s, Set.indicator (Set.Icc (0 : ℝ) (u : ℝ) ×ˢ (Set.univ : Set Ω))
        (fun p => ENNReal.ofReal ((σ (x + B (min p.1.toNNReal u) p.2) ^ 2)⁻¹)) (s, ω) ∂volume := by
    funext ω; refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Icc (0 : ℝ) (u : ℝ) <;> simp [hs]
  rw [hrew2]
  exact hprod_ind.lintegral_prod_left'
lemma measurable_browFilt_clock {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB_cont : ∀ ω, Continuous (fun t => B t ω)) (hσ_meas : Measurable σ) (x : ℝ) (u : ℝ≥0) :
    @Measurable Ω ℝ≥0∞ (browFilt B u) _ (fun ω => clock B σ x ω u) :=
  @measurable_clock_aux Ω (browFilt B u) B σ u (fun _ h => measurable_browFilt_eval h) hB_cont hσ_meas x
private lemma measurable_clockCont_stopped_aux {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    {m : ℝ → ℝ} (a b x : ℝ) (u : ℝ≥0)
    (hB_meas : ∀ r ≤ u, Measurable (B r)) (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (hm_cont : Continuous m)
    (hstop_meas : Measurable (stoppedExit B x a b u)) :
    Measurable (fun ω => clockCont B m x ω (stoppedExit B x a b u ω)) := by
  have hjoint : Measurable (fun p : ℝ × Ω => B (min p.1.toNNReal u) p.2) := by
    have h1 := measurable_B_uncurry_on_Icc hB_cont u
    have hle : browFilt B u ≤ ‹MeasurableSpace Ω› :=
      (measurable_pi_lambda _ fun r : Set.Iic u => hB_meas r.val r.property).comap_le
    exact h1.mono (sup_le_sup_left (MeasurableSpace.comap_mono hle) _) le_rfl
  let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (0 : ℝ) (stoppedExit B x a b u p.2 : ℝ)}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp (hstop_meas.comp measurable_snd)))
  have hrew : (fun ω => clockCont B m x ω (stoppedExit B x a b u ω)) =
      fun ω => ∫ s, Set.indicator S (fun p => m (x + B (min p.1.toNNReal u) p.2)) (s, ω) ∂volume := by
    funext ω
    dsimp only [clockCont]
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) (stoppedExit B x a b u ω : ℝ)
    · have hle : s.toNNReal ≤ u := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
        exact le_trans hs.2 (NNReal.coe_le_coe.mpr (stoppedExit_le B x a b u ω))
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs), min_eq_left hle]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
  rw [hrew]
  exact ((hm_cont.measurable.comp (measurable_const.add hjoint)).indicator hS_m).stronglyMeasurable.integral_prod_left'.measurable
private lemma measurable_stoppedExit_browFilt_aux {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ ω, Continuous (fun t => B t ω)) (a b x : ℝ) (u : ℝ≥0)
    (hsub : browFilt B u ≤ ‹MeasurableSpace Ω›) :
    Measurable (stoppedExit B x a b u) := by
  refine measurable_of_Iic fun r => ?_
  change MeasurableSet {ω | stoppedExit B x a b u ω ≤ r}
  by_cases hur : u ≤ r
  · have : {ω | stoppedExit B x a b u ω ≤ r} = Set.univ :=
      Set.eq_univ_of_forall fun ω => le_trans (stoppedExit_le B x a b u ω) hur
    rw [this]; exact MeasurableSet.univ
  · exact hsub _ (browFilt_mono (le_of_lt (lt_of_not_ge hur)) _ (measurableSet_stoppedExit_le hB_cont x a b u r))
lemma measurable_browFilt_clockCont_stopped {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {m : ℝ → ℝ}
    (hB_cont : ∀ ω, Continuous (fun t => B t ω)) (hm_cont : Continuous m)
    (a b x : ℝ) (u : ℝ≥0) :
    @Measurable Ω ℝ (browFilt B u) _ (fun ω => clockCont B m x ω (stoppedExit B x a b u ω)) := by
  have hstop : @Measurable Ω ℝ≥0 (browFilt B u) _ (stoppedExit B x a b u) :=
    @measurable_stoppedExit_browFilt_aux Ω (browFilt B u) B hB_cont a b x u le_rfl
  exact @measurable_clockCont_stopped_aux Ω (browFilt B u) B m a b x u
    (fun _ h => measurable_browFilt_eval h) hB_cont hm_cont hstop
lemma feynman_kac_general_continuous_at_t {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {m : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (hm_cont : Continuous m) (hm_nn : ∀ y, 0 ≤ m y)
    {a b x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) (t : ℝ≥0)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hg''_cont : Continuous g'') :
    (∫ ω, Real.exp (-clockCont B m x ω (stoppedExit B x a b t ω)) *
        g (x + B (stoppedExit B x a b t ω) ω) ∂P) - g x =
      ∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b t ω : ℝ),
        Real.exp (-clockCont B m x ω s.toNNReal) *
          ((1 / 2 : ℝ) * g'' (x + B s.toNNReal ω) - m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω))) ∂P := by
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  by_cases ht0 : t = 0
  · subst ht0
    have hst0 : ∀ ω, stoppedExit B x a b 0 ω = 0 := fun ω => le_antisymm (stoppedExit_le B x a b 0 ω) bot_le
    simp_rw [hst0, clockCont, NNReal.coe_zero, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul]
    have hgx : (∫ ω, g (x + B 0 ω) ∂P) = g x := by
      have : (fun ω => g (x + B 0 ω)) =ᵐ[P] fun _ => g x := by filter_upwards [hB0_ae] with ω hω0; simp [hω0]
      rw [integral_congr_ae this, integral_const]; simp
    simp [hgx]
  obtain ⟨Mm0, hMm0⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hm_cont.continuousOn
  obtain ⟨Mg0, hMg0⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg_cont.continuousOn
  obtain ⟨Mg20, hMg20⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg''_cont.continuousOn
  let Mm : ℝ := max Mm0 0
  let Mg : ℝ := max Mg0 0
  let Mg2 : ℝ := max Mg20 0
  have hMm_nn : 0 ≤ Mm := le_max_right _ _
  have hMg_nn : 0 ≤ Mg := le_max_right _ _
  have hMg2_nn : 0 ≤ Mg2 := le_max_right _ _
  have hMm : ∀ y ∈ Set.Icc a b, m y ≤ Mm := fun y hy =>
    le_trans (le_abs_self _) (le_trans (by simpa [Real.norm_eq_abs] using hMm0 y hy) (le_max_left _ _))
  have hMg : ∀ y ∈ Set.Icc a b, |g y| ≤ Mg := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hMg0 y hy) (le_max_left _ _)
  have hMg2 : ∀ y ∈ Set.Icc a b, |g'' y| ≤ Mg2 := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hMg20 y hy) (le_max_left _ _)
  let LHS : ℝ := (∫ ω, Real.exp (-clockCont B m x ω (stoppedExit B x a b t ω)) *
      g (x + B (stoppedExit B x a b t ω) ω) ∂P) - g x
  let RHS : ℝ := ∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b t ω : ℝ),
      Real.exp (-clockCont B m x ω s.toNNReal) *
        ((1 / 2 : ℝ) * g'' (x + B s.toNNReal ω) - m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω))) ∂P
  let X : ℝ≥0 → Ω → ℝ := fun u ω => x + B u ω
  let A : Ω → ℝ≥0 → ℝ := fun ω u => clockCont B m x ω u
  let F_int : Ω → ℝ → ℝ := fun ω s =>
    Real.exp (-A ω s.toNNReal) * ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω))
  have hF_cont : ∀ ω, Continuous (F_int ω) := fun ω => by
    have hA_cont : Continuous (fun s : ℝ => A ω s.toNNReal) := by
      have hc : Continuous (fun r : ℝ => m (x + B r.toNNReal ω)) :=
        hm_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
      exact (intervalIntegral.continuous_primitive (fun u v => hc.intervalIntegrable (μ := volume) u v) 0).comp
        (NNReal.continuous_coe.comp continuous_real_toNNReal)
    have hX_cont : Continuous (fun s : ℝ => X s.toNNReal ω) :=
      continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal)
    exact (Real.continuous_exp.comp hA_cont.neg).mul
      ((continuous_const.mul (hg''_cont.comp hX_cont)).sub ((hm_cont.comp hX_cont).mul (hg_cont.comp hX_cont)))
  let errInt : ℕ → Ω → ℝ := fun n ω =>
    let N : ℕ := n + 1
    let h : ℝ≥0 := t / (N : ℝ≥0)
    ∑ k ∈ Finset.range N,
      (Mm * (∫ s in (stoppedExit B x a b ((k : ℝ≥0) * h) ω : ℝ)..(stoppedExit B x a b (((k + 1 : ℕ) : ℝ≥0) * h) ω : ℝ),
          |g (X s.toNNReal ω) - g (X (stoppedExit B x a b ((k : ℝ≥0) * h) ω) ω)|) +
        (A ω (stoppedExit B x a b (((k + 1 : ℕ) : ℝ≥0) * h) ω) - A ω (stoppedExit B x a b ((k : ℝ≥0) * h) ω)) *
          |g (X (stoppedExit B x a b (((k + 1 : ℕ) : ℝ≥0) * h) ω) ω) - g (X (stoppedExit B x a b ((k : ℝ≥0) * h) ω) ω)|)
  let Cconst : ℝ := (t : ℝ) * (Mm ^ 2 * Mg / 2 + Mm * ((1 / 2 : ℝ) * Mg2 + Mm * Mg))
  have herr_bound : ∀ n : ℕ,
      |LHS - RHS| ≤ Cconst * ((t : ℝ) / ((n : ℝ) + 1)) + ∫ ω, errInt n ω ∂P := by
    intro n
    let N : ℕ := n + 1
    let h : ℝ≥0 := t / (N : ℝ≥0)
    have hN_ne : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hNh : (N : ℝ≥0) * h = t := mul_div_cancel₀ t hN_ne
    let uk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * h
    let τk : ℕ → Ω → ℝ≥0 := fun k ω => stoppedExit B x a b (uk k) ω
    have huk_mono : ∀ k, uk k ≤ uk (k + 1) := fun k =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) bot_le
    have hτk_mono : ∀ k ω, τk k ω ≤ τk (k + 1) ω := fun k ω => by
      rw [← ENNReal.coe_le_coe, coe_stoppedExit, coe_stoppedExit]
      exact min_le_min_right _ (ENNReal.coe_le_coe.mpr (huk_mono k))
    have hτk_diff : ∀ k ω, (τk (k + 1) ω : ℝ) - (τk k ω : ℝ) ≤ (h : ℝ) := fun k ω => by
      have h1 : τk (k + 1) ω ≤ τk k ω + h := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_add, coe_stoppedExit, coe_stoppedExit]
        have hu1 : ((uk (k + 1) : ℝ≥0) : ℝ≥0∞) = (uk k : ℝ≥0∞) + (h : ℝ≥0∞) := by
          dsimp only [uk]; push_cast; ring
        rw [hu1]
        rcases le_total (uk k : ℝ≥0∞) (exitTime B x a b ω) with hle | hge
        · rw [min_eq_left hle]; exact min_le_left _ _
        · rw [min_eq_right hge, min_eq_right (le_trans hge le_self_add)]; exact le_self_add
      have h1' : (τk (k + 1) ω : ℝ) ≤ (τk k ω : ℝ) + (h : ℝ) := by exact_mod_cast h1
      linarith
    have hτ0 : ∀ ω, τk 0 ω = 0 := fun ω => by
      dsimp only [τk, uk]; simp [le_antisymm (stoppedExit_le B x a b 0 ω) bot_le]
    have hτN : ∀ ω, τk N ω = stoppedExit B x a b t ω := fun ω => by
      dsimp only [τk, uk]; rw [hNh]
    let Wk : ℕ → Ω → ℝ := fun k ω => Real.exp (-A ω (τk k ω))
    have hWk_bdd : ∀ k ω, 0 ≤ Wk k ω ∧ Wk k ω ≤ 1 := fun k ω =>
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (clockCont_nonneg hm_nn x ω _))⟩
    have hWk_filt : ∀ k, @Measurable Ω ℝ (browFilt B (uk k)) _ (Wk k) := fun k =>
      Real.continuous_exp.measurable.comp
        ((measurable_browFilt_clockCont_stopped hB_cont hm_cont a b x (uk k)).neg)
    have hWk_meas : ∀ k, Measurable (Wk k) := fun k =>
      (hWk_filt k).mono (browFilt_le hB_meas (uk k)) le_rfl
    have hXτ_meas : ∀ k, Measurable (fun ω => X (τk k ω) ω) := fun k => by
      simpa [X, τk, Function.comp_def, Real.toNNReal_coe] using
        ((measurable_B_uncurry hB_meas hB_cont).comp
          ((NNReal.continuous_coe.measurable.comp (measurable_stoppedExit hB_meas hB_cont x a b (uk k))).prodMk measurable_id)).const_add x
    have hdyn_k : ∀ k : ℕ,
        (∫ ω, Wk k ω * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)) ∂P) =
          (1 / 2 : ℝ) * ∫ ω, Wk k ω *
            (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω)) ∂P := fun k =>
      dynkin_C2_stopped_weighted hB hB_meas hB_cont hxa hxb (huk_mono k)
        (hWk_filt k) (hWk_bdd k) hg hg' hg''_cont
    let sliceDiff : ℕ → Ω → ℝ := fun k ω =>
      (Wk (k + 1) ω * g (X (τk (k + 1) ω) ω) - Wk k ω * g (X (τk k ω) ω)) -
        (Wk k ω * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))) +
        ((1 / 2 : ℝ) * (Wk k ω * ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω)) -
          ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s)
    have hslice_bound : ∀ k, ∀ᵐ ω ∂P,
        |sliceDiff k ω| ≤
          ((Mm ^ 2 * Mg / 2 + Mm * ((1 / 2 : ℝ) * Mg2 + Mm * Mg)) * (h : ℝ) ^ 2) +
          (Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
            (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|) := by
      intro k
      filter_upwards [hB0_ae] with ω hω0
      have hIcc_at : ∀ r : ℝ≥0, (r : ℝ≥0∞) ≤ exitTime B x a b ω → X r ω ∈ Set.Icc a b :=
        fun r hr => exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩) hr
      have hIcc_k : X (τk k ω) ω ∈ Set.Icc a b :=
        hIcc_at (τk k ω) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)
      have hIcc_k1 : X (τk (k + 1) ω) ω ∈ Set.Icc a b :=
        hIcc_at (τk (k + 1) ω) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)
      have hIcc_s : ∀ s ∈ Set.Icc (τk k ω : ℝ) (τk (k + 1) ω : ℝ), X s.toNNReal ω ∈ Set.Icc a b := by
        intro s hs
        have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1
        have hs_le : s.toNNReal ≤ τk (k + 1) ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]; exact hs.2
        exact hIcc_at s.toNNReal (le_trans (ENNReal.coe_le_coe.mpr hs_le)
          (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _))
      let ΔA : ℝ := A ω (τk (k + 1) ω) - A ω (τk k ω)
      have hΔA_eq : ΔA = ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), m (X s.toNNReal ω) :=
        clockCont_sub hB_cont hm_cont x ω (τk k ω) (τk (k + 1) ω)
      have hτ_le_r : (τk k ω : ℝ) ≤ (τk (k + 1) ω : ℝ) := NNReal.coe_le_coe.mpr (hτk_mono k ω)
      have hΔA_nn : 0 ≤ ΔA := by
        rw [hΔA_eq]; exact intervalIntegral.integral_nonneg hτ_le_r fun s _ => hm_nn _
      have hΔA_le : ΔA ≤ Mm * (h : ℝ) := by
        rw [hΔA_eq]
        have hc_m : Continuous (fun s : ℝ => m (X s.toNNReal ω)) :=
          hm_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
        calc (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), m (X s.toNNReal ω))
            ≤ ∫ _s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), Mm :=
              intervalIntegral.integral_mono_on hτ_le_r (hc_m.intervalIntegrable _ _)
                intervalIntegrable_const fun s hs => hMm _ (hIcc_s s hs)
          _ = ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) * Mm := by simp
          _ ≤ (h : ℝ) * Mm := mul_le_mul_of_nonneg_right (hτk_diff k ω) hMm_nn
          _ = Mm * (h : ℝ) := mul_comm _ _
      have hW_rel : Wk (k + 1) ω = Wk k ω * Real.exp (-ΔA) := by
        dsimp only [Wk, ΔA]; rw [← Real.exp_add]; congr 1; ring
      have hT1 : (Wk (k + 1) ω * g (X (τk (k + 1) ω) ω) - Wk k ω * g (X (τk k ω) ω)) -
          (Wk k ω * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))) =
          Wk k ω * (Real.exp (-ΔA) - (1 - ΔA)) * g (X (τk (k + 1) ω) ω) -
            Wk k ω * ΔA * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)) -
            Wk k ω * ΔA * g (X (τk k ω) ω) := by
        rw [hW_rel]; ring
      have hT2 : (1 / 2 : ℝ) * (Wk k ω * ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω)) -
          Wk k ω * ΔA * g (X (τk k ω) ω) - ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s =
          ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ),
            ((Wk k ω - Real.exp (-A ω s.toNNReal)) *
                ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)) +
              Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω))) := by
        have hc1 : Continuous (fun s : ℝ => (1 / 2 : ℝ) * (Wk k ω * g'' (X s.toNNReal ω))) :=
          continuous_const.mul (continuous_const.mul (hg''_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))))
        have hc2 : Continuous (fun s : ℝ => Wk k ω * m (X s.toNNReal ω) * g (X (τk k ω) ω)) :=
          (continuous_const.mul (hm_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal)))).mul continuous_const
        have h1 : (1 / 2 : ℝ) * (Wk k ω * ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω)) =
            ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), (1 / 2 : ℝ) * (Wk k ω * g'' (X s.toNNReal ω)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        have h2 : Wk k ω * ΔA * g (X (τk k ω) ω) =
            ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), Wk k ω * m (X s.toNNReal ω) * g (X (τk k ω) ω) := by
          rw [hΔA_eq, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
        have hc12 : Continuous (fun s : ℝ =>
            (1 / 2 : ℝ) * (Wk k ω * g'' (X s.toNNReal ω)) - Wk k ω * m (X s.toNNReal ω) * g (X (τk k ω) ω)) :=
          hc1.sub hc2
        rw [h1, h2, ← intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
          ← intervalIntegral.integral_sub (hc12.intervalIntegrable _ _) ((hF_cont ω).intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        dsimp only [F_int]; ring
      have hsplit : sliceDiff k ω =
          Wk k ω * (Real.exp (-ΔA) - (1 - ΔA)) * g (X (τk (k + 1) ω) ω) -
            Wk k ω * ΔA * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)) +
            ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ),
              ((Wk k ω - Real.exp (-A ω s.toNNReal)) *
                  ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)) +
                Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω))) := by
        dsimp only [sliceDiff]; linarith [hT1, hT2]
      rw [hsplit]
      have hb1 : |Wk k ω * (Real.exp (-ΔA) - (1 - ΔA)) * g (X (τk (k + 1) ω) ω)| ≤
          (Mm ^ 2 * Mg / 2) * (h : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hWk_bdd k ω).1]
        have h1 : |Real.exp (-ΔA) - (1 - ΔA)| ≤ (Mm * (h : ℝ)) ^ 2 / 2 :=
          le_trans (abs_exp_neg_sub_one_sub_le hΔA_nn)
            (div_le_div_of_nonneg_right (pow_le_pow_left₀ hΔA_nn hΔA_le 2) (by norm_num))
        calc Wk k ω * |Real.exp (-ΔA) - (1 - ΔA)| * |g (X (τk (k + 1) ω) ω)|
            ≤ 1 * ((Mm * (h : ℝ)) ^ 2 / 2) * Mg :=
              mul_le_mul (mul_le_mul (hWk_bdd k ω).2 h1 (abs_nonneg _) zero_le_one)
                (hMg _ hIcc_k1) (abs_nonneg _) (by positivity)
          _ = (Mm ^ 2 * Mg / 2) * (h : ℝ) ^ 2 := by ring
      have hb2 : |Wk k ω * ΔA * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))| ≤
          ΔA * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hWk_bdd k ω).1, abs_of_nonneg hΔA_nn]
        exact mul_le_mul_of_nonneg_right
          (by nlinarith [(hWk_bdd k ω).2, hΔA_nn]) (abs_nonneg _)
      have hb3 : |∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ),
            ((Wk k ω - Real.exp (-A ω s.toNNReal)) *
                ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)) +
              Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω)))| ≤
          Mm * ((1 / 2 : ℝ) * Mg2 + Mm * Mg) * (h : ℝ) ^ 2 +
            Mm * ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)| := by
        have hc_int1 : Continuous (fun s : ℝ =>
            (Wk k ω - Real.exp (-A ω s.toNNReal)) *
                ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)) +
              Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω))) := by
          have hcA : Continuous (fun s : ℝ => A ω s.toNNReal) := by
            have hc : Continuous (fun r : ℝ => m (x + B r.toNNReal ω)) :=
              hm_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
            exact (intervalIntegral.continuous_primitive (fun u v => hc.intervalIntegrable (μ := volume) u v) 0).comp
              (NNReal.continuous_coe.comp continuous_real_toNNReal)
          have hcX : Continuous (fun s : ℝ => X s.toNNReal ω) :=
            continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal)
          exact ((continuous_const.sub (Real.continuous_exp.comp hcA.neg)).mul
            ((continuous_const.mul (hg''_cont.comp hcX)).sub ((hm_cont.comp hcX).mul (hg_cont.comp hcX)))).add
            ((continuous_const.mul (hm_cont.comp hcX)).mul ((hg_cont.comp hcX).sub continuous_const))
        have hc_abs : Continuous (fun s : ℝ => |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) :=
          ((hg_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))).sub continuous_const).abs
        have hstep_le : |∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ),
            ((Wk k ω - Real.exp (-A ω s.toNNReal)) *
                ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)) +
              Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω)))| ≤
            ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ),
              (Mm * (h : ℝ) * ((1 / 2 : ℝ) * Mg2 + Mm * Mg) +
                Mm * |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) := by
          calc |∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), _|
              ≤ ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |_| :=
                intervalIntegral.abs_integral_le_integral_abs hτ_le_r
            _ ≤ ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ),
                  (Mm * (h : ℝ) * ((1 / 2 : ℝ) * Mg2 + Mm * Mg) +
                    Mm * |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) := by
                refine intervalIntegral.integral_mono_on hτ_le_r (hc_int1.abs.intervalIntegrable _ _)
                  ((continuous_const.add (continuous_const.mul hc_abs)).intervalIntegrable _ _) fun s hs => ?_
                have hIs := hIcc_s s hs
                have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1
                have hA_diff : |Wk k ω - Real.exp (-A ω s.toNNReal)| ≤ Mm * (h : ℝ) := by
                  have h1 := abs_exp_neg_sub_le (clockCont_nonneg (B := B) hm_nn x ω (τk k ω))
                    (clockCont_nonneg (B := B) hm_nn x ω s.toNNReal)
                  have h2 : A ω (τk k ω) ≤ A ω s.toNNReal := by
                    have hsub := clockCont_sub hB_cont hm_cont x ω (τk k ω) s.toNNReal
                    have hle1 : (τk k ω : ℝ) ≤ (s.toNNReal : ℝ) := by rw [Real.coe_toNNReal s hs_nn]; exact hs.1
                    have hnn : 0 ≤ ∫ r in (τk k ω : ℝ)..(s.toNNReal : ℝ), m (x + B r.toNNReal ω) :=
                      intervalIntegral.integral_nonneg hle1 fun r _ => hm_nn _
                    dsimp only [A]; linarith
                  have h3 : A ω s.toNNReal ≤ A ω (τk (k + 1) ω) := by
                    have hsub := clockCont_sub hB_cont hm_cont x ω s.toNNReal (τk (k + 1) ω)
                    have hle2 : (s.toNNReal : ℝ) ≤ (τk (k + 1) ω : ℝ) := by rw [Real.coe_toNNReal s hs_nn]; exact hs.2
                    have hnn : 0 ≤ ∫ r in (s.toNNReal : ℝ)..(τk (k + 1) ω : ℝ), m (x + B r.toNNReal ω) :=
                      intervalIntegral.integral_nonneg hle2 fun r _ => hm_nn _
                    dsimp only [A]; linarith
                  have habs : |A ω (τk k ω) - A ω s.toNNReal| ≤ ΔA := by
                    rw [abs_of_nonpos (sub_nonpos.mpr h2)]; dsimp only [ΔA]; linarith
                  exact le_trans h1 (le_trans habs hΔA_le)
                have hF_bd : |(1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)| ≤
                    (1 / 2 : ℝ) * Mg2 + Mm * Mg := by
                  calc |(1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)|
                      ≤ |(1 / 2 : ℝ) * g'' (X s.toNNReal ω)| + |m (X s.toNNReal ω) * g (X s.toNNReal ω)| := abs_sub _ _
                    _ = (1 / 2 : ℝ) * |g'' (X s.toNNReal ω)| + m (X s.toNNReal ω) * |g (X s.toNNReal ω)| := by
                        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
                          abs_of_nonneg (hm_nn _)]
                    _ ≤ (1 / 2 : ℝ) * Mg2 + Mm * Mg :=
                        add_le_add (mul_le_mul_of_nonneg_left (hMg2 _ hIs) (by norm_num))
                          (mul_le_mul (hMm _ hIs) (hMg _ hIs) (abs_nonneg _) hMm_nn)
                calc |(Wk k ω - Real.exp (-A ω s.toNNReal)) *
                        ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)) +
                      Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω))|
                    ≤ |(Wk k ω - Real.exp (-A ω s.toNNReal)) *
                        ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω))| +
                      |Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω))| := abs_add_le _ _
                  _ ≤ Mm * (h : ℝ) * ((1 / 2 : ℝ) * Mg2 + Mm * Mg) +
                      Mm * |g (X s.toNNReal ω) - g (X (τk k ω) ω)| := by
                      refine add_le_add ?_ ?_
                      · rw [abs_mul]
                        exact mul_le_mul hA_diff hF_bd (abs_nonneg _) (by positivity)
                      · rw [abs_mul, abs_mul, abs_of_nonneg (hWk_bdd k ω).1, abs_of_nonneg (hm_nn _)]
                        exact mul_le_mul_of_nonneg_right
                          (calc Wk k ω * m (X s.toNNReal ω) ≤ 1 * Mm :=
                                mul_le_mul (hWk_bdd k ω).2 (hMm _ hIs) (hm_nn _) zero_le_one
                            _ = Mm := one_mul _) (abs_nonneg _)
        have hc_mabs : Continuous (fun s : ℝ => Mm * |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) :=
          continuous_const.mul hc_abs
        rw [intervalIntegral.integral_add intervalIntegrable_const (hc_mabs.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hstep_le
        have hterm1 : ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) * (Mm * (h : ℝ) * ((1 / 2 : ℝ) * Mg2 + Mm * Mg)) ≤
            Mm * ((1 / 2 : ℝ) * Mg2 + Mm * Mg) * (h : ℝ) ^ 2 := by
          have hnn : 0 ≤ Mm * (h : ℝ) * ((1 / 2 : ℝ) * Mg2 + Mm * Mg) := by positivity
          calc ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) * (Mm * (h : ℝ) * ((1 / 2 : ℝ) * Mg2 + Mm * Mg))
              ≤ (h : ℝ) * (Mm * (h : ℝ) * ((1 / 2 : ℝ) * Mg2 + Mm * Mg)) :=
                mul_le_mul_of_nonneg_right (hτk_diff k ω) hnn
            _ = Mm * ((1 / 2 : ℝ) * Mg2 + Mm * Mg) * (h : ℝ) ^ 2 := by ring
        linarith
      calc |Wk k ω * (Real.exp (-ΔA) - (1 - ΔA)) * g (X (τk (k + 1) ω) ω) -
              Wk k ω * ΔA * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)) +
              ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ),
                ((Wk k ω - Real.exp (-A ω s.toNNReal)) *
                    ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)) +
                  Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω)))|
          ≤ |Wk k ω * (Real.exp (-ΔA) - (1 - ΔA)) * g (X (τk (k + 1) ω) ω) -
              Wk k ω * ΔA * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))| +
            |∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ),
                ((Wk k ω - Real.exp (-A ω s.toNNReal)) *
                    ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)) +
                  Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω)))| := abs_add_le _ _
        _ ≤ |Wk k ω * (Real.exp (-ΔA) - (1 - ΔA)) * g (X (τk (k + 1) ω) ω)| +
            |Wk k ω * ΔA * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))| +
            |∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ),
                ((Wk k ω - Real.exp (-A ω s.toNNReal)) *
                    ((1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)) +
                  Wk k ω * m (X s.toNNReal ω) * (g (X s.toNNReal ω) - g (X (τk k ω) ω)))| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ _ := by linarith [hb1, hb2, hb3]
    have hA_stopped_meas : ∀ k, Measurable (fun ω => A ω (τk k ω)) := fun k =>
      (measurable_browFilt_clockCont_stopped hB_cont hm_cont a b x (uk k)).mono (browFilt_le hB_meas (uk k)) le_rfl
    have hInt_Wg : ∀ k, Integrable (fun ω => Wk k ω * g (X (τk k ω) ω)) P := fun k => by
      refine Integrable.of_bound ((hWk_meas k).mul (hg_cont.measurable.comp (hXτ_meas k))).aestronglyMeasurable Mg ?_
      filter_upwards [hB0_ae] with ω hω0
      have hIcc := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
        (r := τk k ω) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWk_bdd k ω).1]
      calc Wk k ω * |g (X (τk k ω) ω)| ≤ 1 * Mg := mul_le_mul (hWk_bdd k ω).2 (hMg _ hIcc) (abs_nonneg _) zero_le_one
        _ = Mg := one_mul _
    have hInt_Wg1 : ∀ k, Integrable (fun ω => Wk k ω * g (X (τk (k + 1) ω) ω)) P := fun k => by
      refine Integrable.of_bound ((hWk_meas k).mul (hg_cont.measurable.comp (hXτ_meas (k + 1)))).aestronglyMeasurable Mg ?_
      filter_upwards [hB0_ae] with ω hω0
      have hIcc := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
        (r := τk (k + 1) ω) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWk_bdd k ω).1]
      calc Wk k ω * |g (X (τk (k + 1) ω) ω)| ≤ 1 * Mg := mul_le_mul (hWk_bdd k ω).2 (hMg _ hIcc) (abs_nonneg _) zero_le_one
        _ = Mg := one_mul _
    have hInt_g2 : ∀ k, Integrable (fun ω => Wk k ω * ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω)) P := fun k => by
      let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (τk k p.2 : ℝ) (τk (k + 1) p.2 : ℝ)}
      have hS_m : MeasurableSet S :=
        (measurableSet_lt (NNReal.continuous_coe.measurable.comp
            ((measurable_stoppedExit hB_meas hB_cont x a b (uk k)).comp measurable_snd)) measurable_fst).inter
          (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
            ((measurable_stoppedExit hB_meas hB_cont x a b (uk (k + 1))).comp measurable_snd)))
      have hm_in : Measurable (fun ω => ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω)) := by
        have hrew : (fun ω => ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω)) =
            fun ω => ∫ s, Set.indicator S (fun p => g'' (X p.1.toNNReal p.2)) (s, ω) ∂volume := by
          funext ω
          rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (hτk_mono k ω)), ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          dsimp only
          by_cases hs : s ∈ Set.Ioc (τk k ω : ℝ) (τk (k + 1) ω : ℝ)
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
          · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
        rw [hrew]
        exact ((hg''_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))).indicator
          hS_m).stronglyMeasurable.integral_prod_left'.measurable
      refine Integrable.of_bound ((hWk_meas k).mul hm_in).aestronglyMeasurable ((h : ℝ) * Mg2) ?_
      filter_upwards [hB0_ae] with ω hω0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hWk_bdd k ω).1]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (τk k ω : ℝ)) (b := (τk (k + 1) ω : ℝ)) (C := Mg2)
        (f := fun s => g'' (X s.toNNReal ω)) (fun s hs => by
          rw [Set.uIoc_of_le (NNReal.coe_le_coe.mpr (hτk_mono k ω))] at hs
          have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1.le
          have hs_le : s.toNNReal ≤ τk (k + 1) ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]; exact hs.2
          rw [Real.norm_eq_abs]
          exact hMg2 _ (exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
            (le_trans (ENNReal.coe_le_coe.mpr hs_le) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _))))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτk_mono k ω)))] at h1
      calc Wk k ω * |∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω)|
          ≤ 1 * (Mg2 * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ))) :=
            mul_le_mul (hWk_bdd k ω).2 h1 (abs_nonneg _) zero_le_one
        _ ≤ Mg2 * (h : ℝ) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (hτk_diff k ω) hMg2_nn
        _ = (h : ℝ) * Mg2 := mul_comm _ _
    have hInt_F : ∀ k, Integrable (fun ω => ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s) P := fun k => by
      let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (τk k p.2 : ℝ) (τk (k + 1) p.2 : ℝ)}
      have hS_m : MeasurableSet S :=
        (measurableSet_lt (NNReal.continuous_coe.measurable.comp
            ((measurable_stoppedExit hB_meas hB_cont x a b (uk k)).comp measurable_snd)) measurable_fst).inter
          (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
            ((measurable_stoppedExit hB_meas hB_cont x a b (uk (k + 1))).comp measurable_snd)))
      have hm_A2 : Measurable (fun p : ℝ × Ω => A p.2 p.1.toNNReal) := by
        let S' : Set (ℝ × (ℝ × Ω)) := {q | q.1 ∈ Set.Ioc (0 : ℝ) (q.2.1.toNNReal : ℝ)}
        have hS'_m : MeasurableSet S' :=
          (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
              (continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_snd))))
        have hrew : (fun p : ℝ × Ω => A p.2 p.1.toNNReal) =
            fun p => ∫ r, Set.indicator S' (fun q => m (x + B q.1.toNNReal q.2.2)) (r, p) ∂volume := by
          funext ⟨s, ω⟩
          dsimp only [A, clockCont]
          rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun r => ?_)
          dsimp only
          by_cases hr : r ∈ Set.Ioc (0 : ℝ) (s.toNNReal : ℝ)
          · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show (r, (s, ω)) ∈ S' from hr)]
          · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (show (r, (s, ω)) ∉ S' from hr)]
        rw [hrew]
        have hm3 : Measurable (fun q : ℝ × (ℝ × Ω) => m (x + B q.1.toNNReal q.2.2)) :=
          hm_cont.measurable.comp (measurable_const.add
            ((measurable_B_uncurry hB_meas hB_cont).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
        exact (hm3.indicator hS'_m).stronglyMeasurable.integral_prod_left'.measurable
      have hm_F2 : Measurable (fun p : ℝ × Ω => F_int p.2 p.1) :=
        (Real.continuous_exp.measurable.comp hm_A2.neg).mul
          ((measurable_const.mul (hg''_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont)))).sub
            ((hm_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))).mul
              (hg_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont)))))
      have hm_in : Measurable (fun ω => ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s) := by
        have hrew : (fun ω => ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s) =
            fun ω => ∫ s, Set.indicator S (fun p => F_int p.2 p.1) (s, ω) ∂volume := by
          funext ω
          rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (hτk_mono k ω)), ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          dsimp only
          by_cases hs : s ∈ Set.Ioc (τk k ω : ℝ) (τk (k + 1) ω : ℝ)
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
          · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
        rw [hrew]
        exact (hm_F2.indicator hS_m).stronglyMeasurable.integral_prod_left'.measurable
      refine Integrable.of_bound hm_in.aestronglyMeasurable ((h : ℝ) * ((1 / 2 : ℝ) * Mg2 + Mm * Mg)) ?_
      filter_upwards [hB0_ae] with ω hω0
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (τk k ω : ℝ)) (b := (τk (k + 1) ω : ℝ)) (C := (1 / 2 : ℝ) * Mg2 + Mm * Mg)
        (f := F_int ω) (fun s hs => by
          rw [Set.uIoc_of_le (NNReal.coe_le_coe.mpr (hτk_mono k ω))] at hs
          have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1.le
          have hs_le : s.toNNReal ≤ τk (k + 1) ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]; exact hs.2
          have hIs := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
            (le_trans (ENNReal.coe_le_coe.mpr hs_le) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _))
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-A ω s.toNNReal) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (clockCont_nonneg hm_nn x ω _))
          have hFb : |(1 / 2 : ℝ) * g'' (X s.toNNReal ω) - m (X s.toNNReal ω) * g (X s.toNNReal ω)| ≤
              (1 / 2 : ℝ) * Mg2 + Mm * Mg := by
            calc _ ≤ |(1 / 2 : ℝ) * g'' (X s.toNNReal ω)| + |m (X s.toNNReal ω) * g (X s.toNNReal ω)| := abs_sub _ _
              _ = (1 / 2 : ℝ) * |g'' (X s.toNNReal ω)| + m (X s.toNNReal ω) * |g (X s.toNNReal ω)| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (hm_nn _)]
              _ ≤ (1 / 2 : ℝ) * Mg2 + Mm * Mg :=
                  add_le_add (mul_le_mul_of_nonneg_left (hMg2 _ hIs) (by norm_num))
                    (mul_le_mul (hMm _ hIs) (hMg _ hIs) (abs_nonneg _) hMm_nn)
          calc Real.exp (-A ω s.toNNReal) * _ ≤ 1 * ((1 / 2 : ℝ) * Mg2 + Mm * Mg) :=
                mul_le_mul hexp1 hFb (abs_nonneg _) zero_le_one
            _ = (1 / 2 : ℝ) * Mg2 + Mm * Mg := one_mul _)
      rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτk_mono k ω)))] at h1
      calc ‖∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s‖
          ≤ ((1 / 2 : ℝ) * Mg2 + Mm * Mg) * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := h1
        _ ≤ ((1 / 2 : ℝ) * Mg2 + Mm * Mg) * (h : ℝ) := mul_le_mul_of_nonneg_left (hτk_diff k ω) (by positivity)
        _ = (h : ℝ) * ((1 / 2 : ℝ) * Mg2 + Mm * Mg) := mul_comm _ _
    have hInt_slice : ∀ k, Integrable (sliceDiff k) P := fun k => by
      dsimp only [sliceDiff]
      have hsub1 : Integrable (fun ω => Wk k ω * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))) P := by
        have : (fun ω => Wk k ω * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))) =
            fun ω => Wk k ω * g (X (τk (k + 1) ω) ω) - Wk k ω * g (X (τk k ω) ω) := funext fun ω => by ring
        rw [this]; exact (hInt_Wg1 k).sub (hInt_Wg k)
      exact (((hInt_Wg (k + 1)).sub (hInt_Wg k)).sub hsub1).add (((hInt_g2 k).const_mul _).sub (hInt_F k))
    have hInt_err_k : ∀ k, Integrable (fun ω =>
        Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
          (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|) P := by
      intro k
      let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (τk k p.2 : ℝ) (τk (k + 1) p.2 : ℝ)}
      have hS_m : MeasurableSet S :=
        (measurableSet_lt (NNReal.continuous_coe.measurable.comp
            ((measurable_stoppedExit hB_meas hB_cont x a b (uk k)).comp measurable_snd)) measurable_fst).inter
          (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
            ((measurable_stoppedExit hB_meas hB_cont x a b (uk (k + 1))).comp measurable_snd)))
      have hm1 : Measurable (fun ω => ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) := by
        have hrew : (fun ω => ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) =
            fun ω => ∫ s, Set.indicator S (fun p => |g (X p.1.toNNReal p.2) - g (X (τk k p.2) p.2)|) (s, ω) ∂volume := by
          funext ω
          rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr (hτk_mono k ω)), ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          dsimp only
          by_cases hs : s ∈ Set.Ioc (τk k ω : ℝ) (τk (k + 1) ω : ℝ)
          · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
          · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
        rw [hrew]
        have hm2 : Measurable (fun p : ℝ × Ω => |g (X p.1.toNNReal p.2) - g (X (τk k p.2) p.2)|) :=
          ((hg_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))).sub
            ((hg_cont.measurable.comp (hXτ_meas k)).comp measurable_snd)).abs
        exact (hm2.indicator hS_m).stronglyMeasurable.integral_prod_left'.measurable
      have hint1 : Integrable (fun ω => Mm * ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) P := by
        refine (Integrable.of_bound hm1.aestronglyMeasurable ((h : ℝ) * (2 * Mg)) ?_).const_mul Mm
        filter_upwards [hB0_ae] with ω hω0
        have hIcc_k := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
          (r := τk k ω) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (τk k ω : ℝ)) (b := (τk (k + 1) ω : ℝ)) (C := 2 * Mg)
          (f := fun s => |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) (fun s hs => by
            rw [Set.uIoc_of_le (NNReal.coe_le_coe.mpr (hτk_mono k ω))] at hs
            have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1.le
            have hs_le : s.toNNReal ≤ τk (k + 1) ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]; exact hs.2
            have hIs := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
              (le_trans (ENNReal.coe_le_coe.mpr hs_le) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _))
            rw [Real.norm_eq_abs, abs_abs]
            calc |g (X s.toNNReal ω) - g (X (τk k ω) ω)| ≤ |g (X s.toNNReal ω)| + |g (X (τk k ω) ω)| := abs_sub _ _
              _ ≤ Mg + Mg := add_le_add (hMg _ hIs) (hMg _ hIcc_k)
              _ = 2 * Mg := by ring)
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hτk_mono k ω)))] at h1
        calc ‖∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|‖
            ≤ (2 * Mg) * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := h1
          _ ≤ (2 * Mg) * (h : ℝ) := mul_le_mul_of_nonneg_left (hτk_diff k ω) (by positivity)
          _ = (h : ℝ) * (2 * Mg) := mul_comm _ _
      have hint2 : Integrable (fun ω =>
          (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|) P := by
        have hm2 : Measurable (fun ω =>
            (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|) :=
          ((hA_stopped_meas (k + 1)).sub (hA_stopped_meas k)).mul
            (((hg_cont.measurable.comp (hXτ_meas (k + 1))).sub (hg_cont.measurable.comp (hXτ_meas k))).abs)
        refine Integrable.of_bound hm2.aestronglyMeasurable ((Mm * (h : ℝ)) * (2 * Mg)) ?_
        filter_upwards [hB0_ae] with ω hω0
        have hIcc_k := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
          (r := τk k ω) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)
        have hIcc_k1 := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
          (r := τk (k + 1) ω) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)
        have hΔA_eq := clockCont_sub hB_cont hm_cont x ω (τk k ω) (τk (k + 1) ω)
        have hτ_le_r : (τk k ω : ℝ) ≤ (τk (k + 1) ω : ℝ) := NNReal.coe_le_coe.mpr (hτk_mono k ω)
        have hΔA_nn : 0 ≤ A ω (τk (k + 1) ω) - A ω (τk k ω) := by
          rw [hΔA_eq]; exact intervalIntegral.integral_nonneg hτ_le_r fun _ _ => hm_nn _
        have hΔA_le : A ω (τk (k + 1) ω) - A ω (τk k ω) ≤ Mm * (h : ℝ) := by
          rw [hΔA_eq]
          have hc_m : Continuous (fun s : ℝ => m (X s.toNNReal ω)) :=
            hm_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
          calc (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), m (X s.toNNReal ω))
              ≤ ∫ _s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), Mm :=
                intervalIntegral.integral_mono_on hτ_le_r (hc_m.intervalIntegrable _ _)
                  intervalIntegrable_const fun s hs => by
                    have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1
                    have hs_le : s.toNNReal ≤ τk (k + 1) ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]; exact hs.2
                    exact hMm _ (exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
                      (le_trans (ENNReal.coe_le_coe.mpr hs_le) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)))
            _ = ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) * Mm := by simp
            _ ≤ (h : ℝ) * Mm := mul_le_mul_of_nonneg_right (hτk_diff k ω) hMm_nn
            _ = Mm * (h : ℝ) := mul_comm _ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hΔA_nn, abs_abs]
        refine mul_le_mul hΔA_le ?_ (abs_nonneg _) (by positivity)
        calc |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)| ≤ |g (X (τk (k + 1) ω) ω)| + |g (X (τk k ω) ω)| := abs_sub _ _
          _ ≤ Mg + Mg := add_le_add (hMg _ hIcc_k1) (hMg _ hIcc_k)
          _ = 2 * Mg := by ring
      exact hint1.add hint2
    have hsum_eq : LHS - RHS = ∑ k ∈ Finset.range N, ∫ ω, sliceDiff k ω ∂P := by
      have hslice_int : ∀ k, (∫ ω, sliceDiff k ω ∂P) =
          ((∫ ω, Wk (k + 1) ω * g (X (τk (k + 1) ω) ω) ∂P) - ∫ ω, Wk k ω * g (X (τk k ω) ω) ∂P) -
            ∫ ω, (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s) ∂P := by
        intro k
        dsimp only [sliceDiff]
        have hsub1 : Integrable (fun ω => Wk k ω * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))) P := by
          have : (fun ω => Wk k ω * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))) =
              fun ω => Wk k ω * g (X (τk (k + 1) ω) ω) - Wk k ω * g (X (τk k ω) ω) := funext fun ω => by ring
          rw [this]; exact (hInt_Wg1 k).sub (hInt_Wg k)
        have hInt_diff1 : Integrable (fun ω => Wk (k + 1) ω * g (X (τk (k + 1) ω) ω) - Wk k ω * g (X (τk k ω) ω)) P :=
          (hInt_Wg (k + 1)).sub (hInt_Wg k)
        have hInt_L : Integrable (fun ω => Wk (k + 1) ω * g (X (τk (k + 1) ω) ω) - Wk k ω * g (X (τk k ω) ω) -
            Wk k ω * (g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω))) P := hInt_diff1.sub hsub1
        have hInt_g2h : Integrable (fun ω => (1 / 2 : ℝ) * (Wk k ω * ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω))) P :=
          (hInt_g2 k).const_mul (1 / 2 : ℝ)
        have hInt_R : Integrable (fun ω => (1 / 2 : ℝ) * (Wk k ω * ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), g'' (X s.toNNReal ω)) -
            ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s) P := hInt_g2h.sub (hInt_F k)
        rw [integral_add hInt_L hInt_R, integral_sub hInt_diff1 hsub1,
          integral_sub (hInt_Wg (k + 1)) (hInt_Wg k), integral_sub hInt_g2h (hInt_F k),
          integral_const_mul, hdyn_k k]
        ring
      simp_rw [hslice_int]
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => ∫ ω, Wk k ω * g (X (τk k ω) ω) ∂P) N,
        ← integral_finsetSum _ (fun k _ => hInt_F k)]
      have hW0_int : (∫ ω, Wk 0 ω * g (X (τk 0 ω) ω) ∂P) = g x := by
        have : (fun ω => Wk 0 ω * g (X (τk 0 ω) ω)) =ᵐ[P] fun _ => g x := by
          filter_upwards [hB0_ae] with ω hω0
          simp [Wk, A, X, hτ0 ω, clockCont, hω0]
        rw [integral_congr_ae this, integral_const]; simp
      have hWN_int : (∫ ω, Wk N ω * g (X (τk N ω) ω) ∂P) =
          ∫ ω, Real.exp (-clockCont B m x ω (stoppedExit B x a b t ω)) *
            g (x + B (stoppedExit B x a b t ω) ω) ∂P := by
        congr 1; funext ω; simp [Wk, A, X, hτN ω]
      have hF_tel : ∀ ω, (∑ k ∈ Finset.range N, ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s) =
          ∫ s in (0 : ℝ)..(stoppedExit B x a b t ω : ℝ), F_int ω s := by
        intro ω
        have hsum : ∀ j : ℕ, (∑ k ∈ Finset.range j, ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), F_int ω s) =
            ∫ s in (0 : ℝ)..(τk j ω : ℝ), F_int ω s := by
          intro j
          induction j with
          | zero => simp [hτ0 ω]
          | succ m' ih =>
              rw [Finset.sum_range_succ, ih]
              exact intervalIntegral.integral_add_adjacent_intervals
                ((hF_cont ω).intervalIntegrable _ _) ((hF_cont ω).intervalIntegrable _ _)
        rw [hsum N, hτN ω]
      rw [hW0_int, hWN_int]
      simp_rw [hF_tel]
      rfl
    rw [hsum_eq]
    have hsum_err : (∫ ω, errInt n ω ∂P) =
        ∑ k ∈ Finset.range N, ∫ ω,
          (Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
            (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|) ∂P := by
      dsimp only [errInt]
      exact integral_finsetSum _ (fun k _ => hInt_err_k k)
    rw [hsum_err]
    calc |∑ k ∈ Finset.range N, ∫ ω, sliceDiff k ω ∂P|
        ≤ ∑ k ∈ Finset.range N, |∫ ω, sliceDiff k ω ∂P| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, ∫ ω, |sliceDiff k ω| ∂P :=
          Finset.sum_le_sum fun k _ => abs_integral_le_integral_abs
      _ ≤ ∑ k ∈ Finset.range N, ∫ ω,
            (((Mm ^ 2 * Mg / 2 + Mm * ((1 / 2 : ℝ) * Mg2 + Mm * Mg)) * (h : ℝ) ^ 2) +
              (Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
                (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|)) ∂P :=
          Finset.sum_le_sum fun k _ => integral_mono_ae (hInt_slice k).abs
            ((integrable_const _).add (hInt_err_k k)) (hslice_bound k)
      _ = ∑ k ∈ Finset.range N,
            (((Mm ^ 2 * Mg / 2 + Mm * ((1 / 2 : ℝ) * Mg2 + Mm * Mg)) * (h : ℝ) ^ 2) +
              ∫ ω, (Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
                (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|) ∂P) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_add (integrable_const _) (hInt_err_k k), integral_const]; simp
      _ = (N : ℝ) * ((Mm ^ 2 * Mg / 2 + Mm * ((1 / 2 : ℝ) * Mg2 + Mm * Mg)) * (h : ℝ) ^ 2) +
            ∑ k ∈ Finset.range N, ∫ ω,
              (Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
                (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|) ∂P := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = Cconst * ((t : ℝ) / ((n : ℝ) + 1)) + _ := by
          congr 1
          have hh_real : (h : ℝ) = (t : ℝ) / ((n : ℝ) + 1) := by dsimp only [h, N]; push_cast; rfl
          have hN_real : (N : ℝ) = (n : ℝ) + 1 := by dsimp only [N]; push_cast; rfl
          have hNp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [hh_real, hN_real]; dsimp only [Cconst]; field_simp [hNp.ne']
  have herr_tend : Tendsto (fun n : ℕ => ∫ ω, errInt n ω ∂P) atTop (𝓝 0) := by
    have hzero : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun _ => 4 * (t : ℝ) * Mm * Mg) ?_ (integrable_const _) ?_ ?_
    · intro n
      let N : ℕ := n + 1
      let h : ℝ≥0 := t / (N : ℝ≥0)
      let uk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * h
      let τk : ℕ → Ω → ℝ≥0 := fun k ω => stoppedExit B x a b (uk k) ω
      have hm_sum : Measurable (errInt n) := by
        dsimp only [errInt]
        refine Finset.measurable_sum _ fun k _ => ?_
        let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (τk k p.2 : ℝ) (τk (k + 1) p.2 : ℝ)}
        have hS_m : MeasurableSet S :=
          (measurableSet_lt (NNReal.continuous_coe.measurable.comp
              ((measurable_stoppedExit hB_meas hB_cont x a b (uk k)).comp measurable_snd)) measurable_fst).inter
            (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
              ((measurable_stoppedExit hB_meas hB_cont x a b (uk (k + 1))).comp measurable_snd)))
        have hXτ_m : ∀ j, Measurable (fun ω => X (τk j ω) ω) := fun j => by
          simpa [X, τk, Function.comp_def, Real.toNNReal_coe] using
            ((measurable_B_uncurry hB_meas hB_cont).comp
              ((NNReal.continuous_coe.measurable.comp (measurable_stoppedExit hB_meas hB_cont x a b (uk j))).prodMk measurable_id)).const_add x
        have hA_m : ∀ j, Measurable (fun ω => A ω (τk j ω)) := fun j =>
          (measurable_browFilt_clockCont_stopped hB_cont hm_cont a b x (uk j)).mono (browFilt_le hB_meas (uk j)) le_rfl
        have hm1 : Measurable (fun ω => ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) := by
          have hrew : (fun ω => ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) =
              fun ω => ∫ s, Set.indicator S (fun p => |g (X p.1.toNNReal p.2) - g (X (τk k p.2) p.2)|) (s, ω) ∂volume := by
            funext ω
            have hmono : τk k ω ≤ τk (k + 1) ω := by
              rw [← ENNReal.coe_le_coe, coe_stoppedExit, coe_stoppedExit]
              exact min_le_min_right _ (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) bot_le))
            rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hmono), ← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae (ae_of_all _ fun s => ?_)
            dsimp only
            by_cases hs : s ∈ Set.Ioc (τk k ω : ℝ) (τk (k + 1) ω : ℝ)
            · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
            · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
          rw [hrew]
          have hm2 : Measurable (fun p : ℝ × Ω => |g (X p.1.toNNReal p.2) - g (X (τk k p.2) p.2)|) :=
            ((hg_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))).sub
              ((hg_cont.measurable.comp (hXτ_m k)).comp measurable_snd)).abs
          exact (hm2.indicator hS_m).stronglyMeasurable.integral_prod_left'.measurable
        exact (measurable_const.mul hm1).add
          (((hA_m (k + 1)).sub (hA_m k)).mul (((hg_cont.measurable.comp (hXτ_m (k + 1))).sub (hg_cont.measurable.comp (hXτ_m k))).abs))
      exact hm_sum.aestronglyMeasurable
    · intro n
      filter_upwards [hB0_ae] with ω hω0
      let N : ℕ := n + 1
      let h : ℝ≥0 := t / (N : ℝ≥0)
      have hNh : (N : ℝ≥0) * h = t := mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      let uk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * h
      let τk : ℕ → Ω → ℝ≥0 := fun k ω => stoppedExit B x a b (uk k) ω
      have hτ_mono : ∀ k, τk k ω ≤ τk (k + 1) ω := fun k => by
        rw [← ENNReal.coe_le_coe, coe_stoppedExit, coe_stoppedExit]
        exact min_le_min_right _ (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) bot_le))
      have hnn_term : ∀ k ∈ Finset.range N, 0 ≤
          Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
            (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)| := by
        intro k _
        have h1 : 0 ≤ ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)| :=
          intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr (hτ_mono k)) fun _ _ => abs_nonneg _
        have h2 : 0 ≤ A ω (τk (k + 1) ω) - A ω (τk k ω) := by
          rw [clockCont_sub hB_cont hm_cont x ω (τk k ω) (τk (k + 1) ω)]
          exact intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr (hτ_mono k)) fun _ _ => hm_nn _
        exact add_nonneg (mul_nonneg hMm_nn h1) (mul_nonneg h2 (abs_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg hnn_term)]
      have hterm_le : ∀ k ∈ Finset.range N,
          Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
            (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)| ≤
          4 * Mm * Mg * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by
        intro k _
        have hIcc_k := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
          (r := τk k ω) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)
        have hIcc_k1 := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
          (r := τk (k + 1) ω) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)
        have hle_r : (τk k ω : ℝ) ≤ (τk (k + 1) ω : ℝ) := NNReal.coe_le_coe.mpr (hτ_mono k)
        have h1 : (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) ≤
            (2 * Mg) * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by
          have hc : Continuous (fun s : ℝ => |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) :=
            ((hg_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))).sub continuous_const).abs
          calc _ ≤ ∫ _s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), (2 * Mg) :=
                intervalIntegral.integral_mono_on hle_r (hc.intervalIntegrable _ _) intervalIntegrable_const fun s hs => by
                  have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1
                  have hs_le : s.toNNReal ≤ τk (k + 1) ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]; exact hs.2
                  have hIs := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
                    (le_trans (ENNReal.coe_le_coe.mpr hs_le) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _))
                  calc |g (X s.toNNReal ω) - g (X (τk k ω) ω)| ≤ |g (X s.toNNReal ω)| + |g (X (τk k ω) ω)| := abs_sub _ _
                    _ ≤ Mg + Mg := add_le_add (hMg _ hIs) (hMg _ hIcc_k)
                    _ = 2 * Mg := by ring
            _ = (2 * Mg) * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
        have hΔA_le : A ω (τk (k + 1) ω) - A ω (τk k ω) ≤ Mm * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by
          rw [clockCont_sub hB_cont hm_cont x ω (τk k ω) (τk (k + 1) ω)]
          have hc : Continuous (fun s : ℝ => m (X s.toNNReal ω)) :=
            hm_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
          calc _ ≤ ∫ _s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), Mm :=
                intervalIntegral.integral_mono_on hle_r (hc.intervalIntegrable _ _) intervalIntegrable_const fun s hs => by
                  have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1
                  have hs_le : s.toNNReal ≤ τk (k + 1) ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]; exact hs.2
                  exact hMm _ (exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
                    (le_trans (ENNReal.coe_le_coe.mpr hs_le) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)))
            _ = Mm * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by simp [mul_comm]
        have hdiff_g : |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)| ≤ 2 * Mg := by
          calc _ ≤ |g (X (τk (k + 1) ω) ω)| + |g (X (τk k ω) ω)| := abs_sub _ _
            _ ≤ Mg + Mg := add_le_add (hMg _ hIcc_k1) (hMg _ hIcc_k)
            _ = 2 * Mg := by ring
        have hΔA_nn : 0 ≤ A ω (τk (k + 1) ω) - A ω (τk k ω) := by
          rw [clockCont_sub hB_cont hm_cont x ω (τk k ω) (τk (k + 1) ω)]
          exact intervalIntegral.integral_nonneg hle_r fun _ _ => hm_nn _
        have ha := mul_le_mul_of_nonneg_left h1 hMm_nn
        have hb := mul_le_mul hΔA_le hdiff_g (abs_nonneg _) (mul_nonneg hMm_nn (sub_nonneg.mpr hle_r))
        calc Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
              (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|
            ≤ Mm * ((2 * Mg) * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ))) +
              (Mm * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ))) * (2 * Mg) := add_le_add ha hb
          _ = 4 * Mm * Mg * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by ring
      calc errInt n ω ≤ ∑ k ∈ Finset.range N, (4 * Mm * Mg * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ))) :=
            Finset.sum_le_sum hterm_le
        _ = 4 * Mm * Mg * ∑ k ∈ Finset.range N, ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by rw [← Finset.mul_sum]
        _ = 4 * Mm * Mg * ((τk N ω : ℝ) - (τk 0 ω : ℝ)) := by rw [Finset.sum_range_sub (fun k => (τk k ω : ℝ)) N]
        _ ≤ 4 * Mm * Mg * (t : ℝ) := by
            have h0 : τk 0 ω = 0 := by dsimp only [τk, uk]; simp [le_antisymm (stoppedExit_le B x a b 0 ω) bot_le]
            have hN_le : (τk N ω : ℝ) ≤ (t : ℝ) := by
              dsimp only [τk, uk]; rw [hNh]; exact_mod_cast stoppedExit_le B x a b t ω
            rw [h0, NNReal.coe_zero, sub_zero]
            exact mul_le_mul_of_nonneg_left hN_le (by positivity)
        _ = 4 * (t : ℝ) * Mm * Mg := by ring
    ·
      filter_upwards [hB0_ae] with ω hω0
      rw [Metric.tendsto_atTop]
      intro ε hε
      have huc : UniformContinuousOn (fun s : ℝ => g (X s.toNNReal ω)) (Set.Icc (0 : ℝ) (t : ℝ)) :=
        (isCompact_Icc (a := (0 : ℝ)) (b := (t : ℝ))).uniformContinuousOn_of_continuous
          (hg_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))).continuousOn
      let η : ℝ := ε / (2 * (t : ℝ) * Mm + 1)
      have hη_pos : 0 < η := div_pos hε (by positivity)
      obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
      obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / δ)
      refine ⟨N0, fun n hn => ?_⟩
      let N : ℕ := n + 1
      let h : ℝ≥0 := t / (N : ℝ≥0)
      have hNh : (N : ℝ≥0) * h = t := mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      let uk : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * h
      let τk : ℕ → Ω → ℝ≥0 := fun k ω => stoppedExit B x a b (uk k) ω
      have hh_lt : (h : ℝ) < δ := by
        have hNp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : (t : ℝ) / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN0 (by exact_mod_cast Nat.le_succ_of_le hn)
        have hh_eq : (h : ℝ) = (t : ℝ) / ((n : ℝ) + 1) := by dsimp only [h, N]; push_cast; rfl
        rw [hh_eq, div_lt_iff₀ hNp]
        rw [div_lt_iff₀ hδ_pos] at h1; linarith
      have hτ_mono : ∀ k, τk k ω ≤ τk (k + 1) ω := fun k => by
        rw [← ENNReal.coe_le_coe, coe_stoppedExit, coe_stoppedExit]
        exact min_le_min_right _ (ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) bot_le))
      have hτ_diff : ∀ k, (τk (k + 1) ω : ℝ) - (τk k ω : ℝ) ≤ (h : ℝ) := fun k => by
        have h1 : τk (k + 1) ω ≤ τk k ω + h := by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_add, coe_stoppedExit, coe_stoppedExit]
          have hu1 : ((uk (k + 1) : ℝ≥0) : ℝ≥0∞) = (uk k : ℝ≥0∞) + (h : ℝ≥0∞) := by
            dsimp only [uk]; push_cast; ring
          rw [hu1]
          rcases le_total (uk k : ℝ≥0∞) (exitTime B x a b ω) with hle | hge
          · rw [min_eq_left hle]; exact min_le_left _ _
          · rw [min_eq_right hge, min_eq_right (le_trans hge le_self_add)]; exact le_self_add
        have h1' : (τk (k + 1) ω : ℝ) ≤ (τk k ω : ℝ) + (h : ℝ) := by exact_mod_cast h1
        linarith
      have hnn_err : 0 ≤ errInt n ω := Finset.sum_nonneg fun k _ => by
        have h1 : 0 ≤ ∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)| :=
          intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr (hτ_mono k)) fun _ _ => abs_nonneg _
        have h2 : 0 ≤ A ω (τk (k + 1) ω) - A ω (τk k ω) := by
          rw [clockCont_sub hB_cont hm_cont x ω (τk k ω) (τk (k + 1) ω)]
          exact intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr (hτ_mono k)) fun _ _ => hm_nn _
        exact add_nonneg (mul_nonneg hMm_nn h1) (mul_nonneg h2 (abs_nonneg _))
      have hterm_η : ∀ k ∈ Finset.range N,
          Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
            (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)| ≤
          2 * Mm * η * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by
        intro k hk
        have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
        have hτk1_le_t : (τk (k + 1) ω : ℝ) ≤ (t : ℝ) := by
          have : τk (k + 1) ω ≤ uk (k + 1) := stoppedExit_le B x a b (uk (k + 1)) ω
          have hu_le : uk (k + 1) ≤ t := by
            dsimp only [uk]; rw [← hNh]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) bot_le
          exact_mod_cast le_trans this hu_le
        have hle_r : (τk k ω : ℝ) ≤ (τk (k + 1) ω : ℝ) := NNReal.coe_le_coe.mpr (hτ_mono k)
        have hmem_k : (τk k ω : ℝ) ∈ Set.Icc (0 : ℝ) (t : ℝ) := ⟨NNReal.coe_nonneg _, le_trans hle_r hτk1_le_t⟩
        have hmem_k1 : (τk (k + 1) ω : ℝ) ∈ Set.Icc (0 : ℝ) (t : ℝ) := ⟨NNReal.coe_nonneg _, hτk1_le_t⟩
        have hosc : ∀ s ∈ Set.Icc (τk k ω : ℝ) (τk (k + 1) ω : ℝ),
            |g (X s.toNNReal ω) - g (X (τk k ω) ω)| ≤ η := by
          intro s hs
          have hs_mem : s ∈ Set.Icc (0 : ℝ) (t : ℝ) := ⟨le_trans (NNReal.coe_nonneg _) hs.1, le_trans hs.2 hτk1_le_t⟩
          have hdist_s : dist s (τk k ω : ℝ) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            exact lt_of_le_of_lt (by linarith [hs.2, hτ_diff k]) hh_lt
          have h := hδ_uc s hs_mem (τk k ω : ℝ) hmem_k hdist_s
          simpa [Real.dist_eq, Real.toNNReal_coe] using h.le
        have h1 : (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) ≤
            η * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by
          have hc : Continuous (fun s : ℝ => |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) :=
            ((hg_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))).sub continuous_const).abs
          calc _ ≤ ∫ _s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), η :=
                intervalIntegral.integral_mono_on hle_r (hc.intervalIntegrable _ _) intervalIntegrable_const hosc
            _ = η * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by simp [mul_comm]
        have hΔA_le : A ω (τk (k + 1) ω) - A ω (τk k ω) ≤ Mm * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by
          rw [clockCont_sub hB_cont hm_cont x ω (τk k ω) (τk (k + 1) ω)]
          have hc : Continuous (fun s : ℝ => m (X s.toNNReal ω)) :=
            hm_cont.comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
          calc _ ≤ ∫ _s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), Mm :=
                intervalIntegral.integral_mono_on hle_r (hc.intervalIntegrable _ _) intervalIntegrable_const fun s hs => by
                  have hs_nn : 0 ≤ s := le_trans (NNReal.coe_nonneg _) hs.1
                  have hs_le : s.toNNReal ≤ τk (k + 1) ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs_nn]; exact hs.2
                  exact hMm _ (exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
                    (le_trans (ENNReal.coe_le_coe.mpr hs_le) (by dsimp only [τk]; rw [coe_stoppedExit]; exact min_le_right _ _)))
            _ = Mm * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by simp [mul_comm]
        have hosc_end : |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)| ≤ η := by
          simpa [Real.toNNReal_coe] using hosc (τk (k + 1) ω : ℝ) ⟨hle_r, le_rfl⟩
        have hΔA_nn : 0 ≤ A ω (τk (k + 1) ω) - A ω (τk k ω) := by
          rw [clockCont_sub hB_cont hm_cont x ω (τk k ω) (τk (k + 1) ω)]
          exact intervalIntegral.integral_nonneg hle_r fun _ _ => hm_nn _
        have ha := mul_le_mul_of_nonneg_left h1 hMm_nn
        have hb := mul_le_mul hΔA_le hosc_end (abs_nonneg _) (mul_nonneg hMm_nn (sub_nonneg.mpr hle_r))
        calc Mm * (∫ s in (τk k ω : ℝ)..(τk (k + 1) ω : ℝ), |g (X s.toNNReal ω) - g (X (τk k ω) ω)|) +
              (A ω (τk (k + 1) ω) - A ω (τk k ω)) * |g (X (τk (k + 1) ω) ω) - g (X (τk k ω) ω)|
            ≤ Mm * (η * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ))) +
              (Mm * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ))) * η := add_le_add ha hb
          _ = 2 * Mm * η * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ)) := by ring
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_err]
      calc errInt n ω ≤ ∑ k ∈ Finset.range N, (2 * Mm * η * ((τk (k + 1) ω : ℝ) - (τk k ω : ℝ))) :=
            Finset.sum_le_sum hterm_η
        _ = 2 * Mm * η * ((τk N ω : ℝ) - (τk 0 ω : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => (τk k ω : ℝ)) N]
        _ ≤ 2 * Mm * η * (t : ℝ) := by
            have h0 : τk 0 ω = 0 := by dsimp only [τk, uk]; simp [le_antisymm (stoppedExit_le B x a b 0 ω) bot_le]
            have hN_le : (τk N ω : ℝ) ≤ (t : ℝ) := by
              dsimp only [τk, uk]; rw [hNh]; exact_mod_cast stoppedExit_le B x a b t ω
            rw [h0, NNReal.coe_zero, sub_zero]
            exact mul_le_mul_of_nonneg_left hN_le (by positivity)
        _ < ε := by
            have hden : 0 < 2 * (t : ℝ) * Mm + 1 := by positivity
            have h1 : 2 * Mm * η * (t : ℝ) = (2 * (t : ℝ) * Mm) / (2 * (t : ℝ) * Mm + 1) * ε := by
              dsimp only [η]; ring
            rw [h1]
            have hlt1 : (2 * (t : ℝ) * Mm) / (2 * (t : ℝ) * Mm + 1) < 1 := by
              rw [div_lt_one hden]; linarith
            simpa [one_mul] using mul_lt_mul_of_pos_right hlt1 hε
  have hrhs_tend : Tendsto (fun n : ℕ => Cconst * ((t : ℝ) / ((n : ℝ) + 1)) + ∫ ω, errInt n ω ∂P) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (t : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, mul_one] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
    simpa using (h1.const_mul Cconst).add herr_tend
  have hle0 : |LHS - RHS| ≤ 0 :=
    ge_of_tendsto hrhs_tend (Filter.Eventually.of_forall herr_bound)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
lemma feynman_kac_general_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {m : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (hm_cont : Continuous m) (hm_nn : ∀ y, 0 ≤ m y)
    {a b x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b)
    {g g' g'' : ℝ → ℝ}
    (hg : ∀ z, HasDerivAt g (g' z) z) (hg' : ∀ z, HasDerivAt g' (g'' z) z)
    (hg''_cont : Continuous g'') :
    (∫ ω, Real.exp (-clockCont B m x ω (exitTime B x a b ω).toNNReal) *
        g (x + B (exitTime B x a b ω).toNNReal ω) ∂P) - g x =
      ∫ ω, (∫ s in (0 : ℝ)..((exitTime B x a b ω).toNNReal : ℝ),
        Real.exp (-clockCont B m x ω s.toNNReal) *
          ((1 / 2 : ℝ) * g'' (x + B s.toNNReal ω) - m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω))) ∂P := by
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hfin_ae : ∀ᵐ ω ∂P, exitTime B x a b ω < ∞ := exitTime_lt_top_ae hB hB_meas hB_cont hxa hxb
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt
  obtain ⟨Mm0, hMm0⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hm_cont.continuousOn
  obtain ⟨Mg0, hMg0⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg_cont.continuousOn
  obtain ⟨Mg20, hMg20⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hg''_cont.continuousOn
  let Mm : ℝ := max Mm0 0
  let Mg : ℝ := max Mg0 0
  let Mg2 : ℝ := max Mg20 0
  let K : ℝ := (1 / 2 : ℝ) * Mg2 + Mm * Mg
  have hMm : ∀ y ∈ Set.Icc a b, m y ≤ Mm := fun y hy =>
    le_trans (le_abs_self _) (le_trans (by simpa [Real.norm_eq_abs] using hMm0 y hy) (le_max_left _ _))
  have hMg : ∀ y ∈ Set.Icc a b, |g y| ≤ Mg := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hMg0 y hy) (le_max_left _ _)
  have hMg2 : ∀ y ∈ Set.Icc a b, |g'' y| ≤ Mg2 := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hMg20 y hy) (le_max_left _ _)
  have hτ_int : Integrable (fun ω => ((exitTime B x a b ω).toNNReal : ℝ)) P := by
    have hm : Measurable (fun ω => ((exitTime B x a b ω).toNNReal : ℝ)) :=
      NNReal.continuous_coe.measurable.comp (ENNReal.measurable_toNNReal.comp (measurable_exitTime hB_meas hB_cont x a b))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    have hle : (∫⁻ ω, ENNReal.ofReal ((exitTime B x a b ω).toNNReal : ℝ) ∂P) ≤
        ∫⁻ ω, exitTime B x a b ω ∂P :=
      lintegral_mono fun ω => by rw [ENNReal.ofReal_coe_nnreal]; exact ENNReal.coe_toNNReal_le_self
    exact lt_of_le_of_lt (le_trans hle (lintegral_exitTime_le hB hB_meas hB_cont hxa hxb)) ENNReal.ofReal_lt_top
  have hlimL : Tendsto (fun n : ℕ =>
      (∫ ω, Real.exp (-clockCont B m x ω (stoppedExit B x a b (n : ℝ≥0) ω)) *
          g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) ∂P) - g x) atTop
      (𝓝 ((∫ ω, Real.exp (-clockCont B m x ω (exitTime B x a b ω).toNNReal) *
          g (x + B (exitTime B x a b ω).toNNReal ω) ∂P) - g x)) := by
    refine (tendsto_integral_of_dominated_convergence (fun _ => Mg) ?_ (integrable_const Mg) ?_ ?_).sub_const _
    · intro n
      have hA_m : Measurable (fun ω => clockCont B m x ω (stoppedExit B x a b (n : ℝ≥0) ω)) :=
        (measurable_browFilt_clockCont_stopped hB_cont hm_cont a b x (n : ℝ≥0)).mono (browFilt_le hB_meas _) le_rfl
      have hX_m : Measurable (fun ω => x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) := by
        simpa [Function.comp_def, Real.toNNReal_coe] using
          ((measurable_B_uncurry hB_meas hB_cont).comp
            ((NNReal.continuous_coe.measurable.comp (measurable_stoppedExit hB_meas hB_cont x a b n)).prodMk measurable_id)).const_add x
      exact ((Real.continuous_exp.measurable.comp hA_m.neg).mul (hg_cont.measurable.comp hX_m)).aestronglyMeasurable
    · intro n
      filter_upwards [hB0_ae] with ω hω0
      have hIcc := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
        (r := stoppedExit B x a b (n : ℝ≥0) ω) (by rw [coe_stoppedExit]; exact min_le_right _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-clockCont B m x ω (stoppedExit B x a b (n : ℝ≥0) ω)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (clockCont_nonneg hm_nn x ω _))
      calc _ ≤ 1 * Mg := mul_le_mul hexp1 (hMg _ hIcc) (abs_nonneg _) zero_le_one
        _ = Mg := one_mul _
    · filter_upwards [hfin_ae] with ω hfin
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ((exitTime B x a b ω).toNNReal : ℝ)) fun n hn => ?_
      have heq : stoppedExit B x a b (n : ℝ≥0) ω = (exitTime B x a b ω).toNNReal := by
        apply ENNReal.coe_injective
        rw [coe_stoppedExit, ENNReal.coe_toNNReal hfin.ne, min_eq_right]
        calc exitTime B x a b ω = ((exitTime B x a b ω).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin.ne).symm
          _ ≤ ((n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (by exact_mod_cast le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn))
      rw [heq]
  have hlimR : Tendsto (fun n : ℕ =>
      ∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ),
        Real.exp (-clockCont B m x ω s.toNNReal) *
          ((1 / 2 : ℝ) * g'' (x + B s.toNNReal ω) - m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω))) ∂P) atTop
      (𝓝 (∫ ω, (∫ s in (0 : ℝ)..((exitTime B x a b ω).toNNReal : ℝ),
        Real.exp (-clockCont B m x ω s.toNNReal) *
          ((1 / 2 : ℝ) * g'' (x + B s.toNNReal ω) - m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω))) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => K * ((exitTime B x a b ω).toNNReal : ℝ)) ?_
      (hτ_int.const_mul K) ?_ ?_
    · intro n
      let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (0 : ℝ) (stoppedExit B x a b (n : ℝ≥0) p.2 : ℝ)}
      have hS_m : MeasurableSet S :=
        (measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
            ((measurable_stoppedExit hB_meas hB_cont x a b n).comp measurable_snd)))
      have hm_A2 : Measurable (fun p : ℝ × Ω => clockCont B m x p.2 p.1.toNNReal) := by
        let S' : Set (ℝ × (ℝ × Ω)) := {q | q.1 ∈ Set.Ioc (0 : ℝ) (q.2.1.toNNReal : ℝ)}
        have hS'_m : MeasurableSet S' :=
          (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
              (continuous_real_toNNReal.measurable.comp (measurable_fst.comp measurable_snd))))
        have hrew : (fun p : ℝ × Ω => clockCont B m x p.2 p.1.toNNReal) =
            fun p => ∫ r, Set.indicator S' (fun q => m (x + B q.1.toNNReal q.2.2)) (r, p) ∂volume := by
          funext ⟨s, ω⟩
          dsimp only [clockCont]
          rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_indicator measurableSet_Ioc]
          refine integral_congr_ae (ae_of_all _ fun r => ?_)
          dsimp only
          by_cases hr : r ∈ Set.Ioc (0 : ℝ) (s.toNNReal : ℝ)
          · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (show (r, (s, ω)) ∈ S' from hr)]
          · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (show (r, (s, ω)) ∉ S' from hr)]
        rw [hrew]
        have hm3 : Measurable (fun q : ℝ × (ℝ × Ω) => m (x + B q.1.toNNReal q.2.2)) :=
          hm_cont.measurable.comp (measurable_const.add
            ((measurable_B_uncurry hB_meas hB_cont).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
        exact (hm3.indicator hS'_m).stronglyMeasurable.integral_prod_left'.measurable
      have hm_F : Measurable (fun p : ℝ × Ω =>
          Real.exp (-clockCont B m x p.2 p.1.toNNReal) *
            ((1 / 2 : ℝ) * g'' (x + B p.1.toNNReal p.2) - m (x + B p.1.toNNReal p.2) * g (x + B p.1.toNNReal p.2))) :=
        (Real.continuous_exp.measurable.comp hm_A2.neg).mul
          ((measurable_const.mul (hg''_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont)))).sub
            ((hm_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))).mul
              (hg_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont)))))
      have hrew : (fun ω => ∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ),
          Real.exp (-clockCont B m x ω s.toNNReal) *
            ((1 / 2 : ℝ) * g'' (x + B s.toNNReal ω) - m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω))) =
          fun ω => ∫ s, Set.indicator S (fun p =>
            Real.exp (-clockCont B m x p.2 p.1.toNNReal) *
              ((1 / 2 : ℝ) * g'' (x + B p.1.toNNReal p.2) - m (x + B p.1.toNNReal p.2) * g (x + B p.1.toNNReal p.2)))
            (s, ω) ∂volume := by
        funext ω
        rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only
        by_cases hs : s ∈ Set.Ioc (0 : ℝ) (stoppedExit B x a b (n : ℝ≥0) ω : ℝ)
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
      rw [hrew]
      exact (hm_F.indicator hS_m).stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    · intro n
      filter_upwards [hB0_ae, hfin_ae] with ω hω0 hfin
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
        (b := (stoppedExit B x a b (n : ℝ≥0) ω : ℝ)) (C := K)
        (f := fun s => Real.exp (-clockCont B m x ω s.toNNReal) *
          ((1 / 2 : ℝ) * g'' (x + B s.toNNReal ω) - m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω)))
        (fun s hs => by
          rw [Set.uIoc_of_le (NNReal.coe_nonneg _)] at hs
          have hs_le : s.toNNReal ≤ stoppedExit B x a b (n : ℝ≥0) ω := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2
          have hIs := exitTime_Icc_of_le hB_cont (show a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩)
            (le_trans (ENNReal.coe_le_coe.mpr hs_le) (by rw [coe_stoppedExit]; exact min_le_right _ _))
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hexp1 : Real.exp (-clockCont B m x ω s.toNNReal) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (clockCont_nonneg hm_nn x ω _))
          have hFb : |(1 / 2 : ℝ) * g'' (x + B s.toNNReal ω) - m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω)| ≤ K := by
            calc _ ≤ |(1 / 2 : ℝ) * g'' (x + B s.toNNReal ω)| + |m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω)| := abs_sub _ _
              _ = (1 / 2 : ℝ) * |g'' (x + B s.toNNReal ω)| + m (x + B s.toNNReal ω) * |g (x + B s.toNNReal ω)| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (hm_nn _)]
              _ ≤ K := add_le_add (mul_le_mul_of_nonneg_left (hMg2 _ hIs) (by norm_num))
                  (mul_le_mul (hMm _ hIs) (hMg _ hIs) (abs_nonneg _) (le_max_right _ _))
          calc _ ≤ 1 * K := mul_le_mul hexp1 hFb (abs_nonneg _) zero_le_one
            _ = K := one_mul _)
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h1
      have hle : (stoppedExit B x a b (n : ℝ≥0) ω : ℝ) ≤ ((exitTime B x a b ω).toNNReal : ℝ) := by
        rw [NNReal.coe_le_coe, ← ENNReal.coe_le_coe, coe_stoppedExit, ENNReal.coe_toNNReal hfin.ne]
        exact min_le_right _ _
      exact le_trans h1 (mul_le_mul_of_nonneg_left hle (by positivity))
    · filter_upwards [hfin_ae] with ω hfin
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ((exitTime B x a b ω).toNNReal : ℝ)) fun n hn => ?_
      have heq : stoppedExit B x a b (n : ℝ≥0) ω = (exitTime B x a b ω).toNNReal := by
        apply ENNReal.coe_injective
        rw [coe_stoppedExit, ENNReal.coe_toNNReal hfin.ne, min_eq_right]
        calc exitTime B x a b ω = ((exitTime B x a b ω).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin.ne).symm
          _ ≤ ((n : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr (by exact_mod_cast le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn))
      rw [heq]
  have hEq_n : ∀ n : ℕ,
      (∫ ω, Real.exp (-clockCont B m x ω (stoppedExit B x a b (n : ℝ≥0) ω)) *
          g (x + B (stoppedExit B x a b (n : ℝ≥0) ω) ω) ∂P) - g x =
        ∫ ω, (∫ s in (0 : ℝ)..(stoppedExit B x a b (n : ℝ≥0) ω : ℝ),
          Real.exp (-clockCont B m x ω s.toNNReal) *
            ((1 / 2 : ℝ) * g'' (x + B s.toNNReal ω) - m (x + B s.toNNReal ω) * g (x + B s.toNNReal ω))) ∂P :=
    fun n => feynman_kac_general_continuous_at_t hB hB_meas hB_cont hm_cont hm_nn hxa hxb (n : ℝ≥0) hg hg' hg''_cont
  simp_rw [hEq_n] at hlimL
  exact tendsto_nhds_unique hlimL hlimR
lemma measurable_clock_exitTime {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB_meas : ∀ t, Measurable (B t)) (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (hσ_meas : Measurable σ) (x a b : ℝ) :
    Measurable (fun ω => clock B σ x ω (exitTime B x a b ω).toNNReal) := by
  let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Icc (0 : ℝ) ((exitTime B x a b p.2).toNNReal : ℝ)}
  have hS_m : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_toNNReal.comp ((measurable_exitTime hB_meas hB_cont x a b).comp measurable_snd))))
  have hrew : (fun ω => clock B σ x ω (exitTime B x a b ω).toNNReal) =
      fun ω => ∫⁻ s, Set.indicator S
        (fun p => ENNReal.ofReal ((σ (x + B p.1.toNNReal p.2) ^ 2)⁻¹)) (s, ω) ∂volume := by
    funext ω; dsimp only [clock]
    rw [← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun s => ?_
    by_cases hs : s ∈ Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
  rw [hrew]
  have hm : Measurable (fun p : ℝ × Ω => ENNReal.ofReal ((σ (x + B p.1.toNNReal p.2) ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (((hσ_meas.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))).pow_const 2).inv)
  exact (hm.indicator hS_m).lintegral_prod_left'
lemma measurable_clockCont_exitTime {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {m : ℝ → ℝ}
    (hB_meas : ∀ t, Measurable (B t)) (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (hm_cont : Continuous m) (x a b : ℝ) :
    Measurable (fun ω => clockCont B m x ω (exitTime B x a b ω).toNNReal) := by
  let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (0 : ℝ) ((exitTime B x a b p.2).toNNReal : ℝ)}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_toNNReal.comp ((measurable_exitTime hB_meas hB_cont x a b).comp measurable_snd))))
  have hrew : (fun ω => clockCont B m x ω (exitTime B x a b ω).toNNReal) =
      fun ω => ∫ s, Set.indicator S (fun p => m (x + B p.1.toNNReal p.2)) (s, ω) ∂volume := by
    funext ω; dsimp only [clockCont]
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    dsimp only
    by_cases hs : s ∈ Set.Ioc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
  rw [hrew]
  have hm : Measurable (fun p : ℝ × Ω => m (x + B p.1.toNNReal p.2)) :=
    hm_cont.measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))
  exact (hm.indicator hS_m).stronglyMeasurable.integral_prod_left'.measurable
lemma integral_occ_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    {a b x : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b)
    {f g : ℝ → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_int : IntegrableOn f (Set.Icc a b) volume) (hg_int : IntegrableOn g (Set.Icc a b) volume) :
    let D_e : Ω → ℝ≥0∞ := fun ω =>
      ∫⁻ s in Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ),
        ENNReal.ofReal |f (x + B s.toNNReal ω) - g (x + B s.toNNReal ω)|
    Measurable D_e ∧
    (∀ᵐ ω ∂P, D_e ω < ∞) ∧
    Integrable (fun ω => (D_e ω).toReal) P ∧
    (∫ ω, (D_e ω).toReal ∂P) ≤ 2 * (b - a) * ∫ y in a..b, |f y - g y| := by
  intro D_e
  have hfg_meas : Measurable (fun y => ENNReal.ofReal |f y - g y|) :=
    ENNReal.measurable_ofReal.comp (hf_meas.sub hg_meas).abs
  have hD_meas : Measurable D_e := by
    let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Icc (0 : ℝ) ((exitTime B x a b p.2).toNNReal : ℝ)}
    have hS_m : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp
          (ENNReal.measurable_toNNReal.comp ((measurable_exitTime hB_meas hB_cont x a b).comp measurable_snd))))
    have hrew : D_e = fun ω => ∫⁻ s, Set.indicator S
        (fun p => ENNReal.ofReal |f (x + B p.1.toNNReal p.2) - g (x + B p.1.toNNReal p.2)|) (s, ω) ∂volume := by
      funext ω; dsimp only [D_e]
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun s => ?_
      by_cases hs : s ∈ Set.Icc (0 : ℝ) ((exitTime B x a b ω).toNNReal : ℝ)
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
    rw [hrew]
    exact ((hfg_meas.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))).indicator
      hS_m).lintegral_prod_left'
  have hocc := occupation_measure_eq hB hB_meas hB_cont hab hxa hxb hfg_meas
  have habs_int : IntegrableOn (fun y => |f y - g y|) (Set.Icc a b) volume := (hf_int.sub hg_int).abs
  have hlint_ab : (∫⁻ y in Set.Icc a b, ENNReal.ofReal |f y - g y|) =
      ENNReal.ofReal (∫ y in a..b, |f y - g y|) := by
    rw [← ofReal_integral_eq_lintegral_ofReal habs_int (ae_of_all _ fun _ => abs_nonneg _),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  have hlint_le : (∫⁻ ω, D_e ω ∂P) ≤ ENNReal.ofReal (2 * (b - a) * ∫ y in a..b, |f y - g y|) := by
    calc (∫⁻ ω, D_e ω ∂P)
        = ∫⁻ y in Set.Icc a b, ENNReal.ofReal (greenFunc a b x y) * ENNReal.ofReal |f y - g y| := hocc
      _ ≤ ∫⁻ y in Set.Icc a b, ENNReal.ofReal (2 * (b - a)) * ENNReal.ofReal |f y - g y| :=
          lintegral_mono fun y => by gcongr; exact greenFunc_le hab hxa hxb y
      _ = ENNReal.ofReal (2 * (b - a)) * ∫⁻ y in Set.Icc a b, ENNReal.ofReal |f y - g y| :=
          lintegral_const_mul _ hfg_meas
      _ = ENNReal.ofReal (2 * (b - a)) * ENNReal.ofReal (∫ y in a..b, |f y - g y|) := by rw [hlint_ab]
      _ = ENNReal.ofReal (2 * (b - a) * ∫ y in a..b, |f y - g y|) :=
          (ENNReal.ofReal_mul (by linarith)).symm
  have hfin : ∀ᵐ ω ∂P, D_e ω < ∞ :=
    ae_lt_top hD_meas (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top).ne
  have hint : Integrable (fun ω => (D_e ω).toReal) P := by
    refine ⟨(ENNReal.measurable_toReal.comp hD_meas).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
    have hEq : (∫⁻ ω, ENNReal.ofReal (D_e ω).toReal ∂P) = ∫⁻ ω, D_e ω ∂P :=
      lintegral_congr_ae (hfin.mono fun ω h => ENNReal.ofReal_toReal h.ne)
    rw [hEq]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hint_le : (∫ ω, (D_e ω).toReal ∂P) ≤ 2 * (b - a) * ∫ y in a..b, |f y - g y| := by
    have hEq : ENNReal.ofReal (∫ ω, (D_e ω).toReal ∂P) = ∫⁻ ω, D_e ω ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      exact lintegral_congr_ae (hfin.mono fun ω h => ENNReal.ofReal_toReal h.ne)
    have hnn_rhs : 0 ≤ 2 * (b - a) * ∫ y in a..b, |f y - g y| :=
      mul_nonneg (by linarith) (intervalIntegral.integral_nonneg hab.le fun _ _ => abs_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff hnn_rhs).mp (hEq ▸ hlint_le)
  exact ⟨hD_meas, hfin, hint, hint_le⟩
lemma feynman_kac_stopped {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    {a b x : ℝ} (hab : a < b) (hxa : a ≤ x) (hxb : x ≤ b)
    {u : ℝ → ℝ} (hu : IsSLSolOn (fun y => (σ y ^ 2)⁻¹) a b u) :
    (∫ ω, Real.exp (-(clock B σ x ω (exitTime B x a b ω).toNNReal).toReal) *
        u (x + B (exitTime B x a b ω).toNNReal ω) ∂P) = u x := by
  let m : ℝ → ℝ := fun y => (σ y ^ 2)⁻¹
  have hm_nn : ∀ y, 0 ≤ m y := fun y => inv_nonneg.mpr (sq_nonneg _)
  have hm_meas : Measurable m := (hσ_meas.pow_const 2).inv
  obtain ⟨α, β, hu_ivp⟩ := hu
  obtain ⟨Mu0, hMu0⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hu_ivp.1
  let Mu : ℝ := max Mu0 0
  have hMu_nn : 0 ≤ Mu := le_max_right _ _
  have hMu : ∀ y ∈ Set.Icc a b, |u y| ≤ Mu := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hMu0 y hy) (le_max_left _ _)
  obtain ⟨seq, hseq_cont, hseq_nn, hseq_tend⟩ :=
    exists_continuous_nonneg_approx_L1 hab.le hm_nn (hσ_loc a b)
  have hex_un : ∀ n, ∃ (un un' : ℝ → ℝ),
      IsSLIVP (seq n) a b α β un ∧
      (∀ z, HasDerivAt un (un' z) z) ∧
      (∀ z, HasDerivAt un' (2 * seq n z * un z) z) := by
    intro n
    let mn_shift : ℝ → ℝ := fun z => seq n (z + a)
    have hms_nn : ∀ z, 0 ≤ mn_shift z := fun z => hseq_nn n _
    have hms_loc : ∀ c d, IntegrableOn mn_shift (Set.Icc c d) volume :=
      fun c d => ((hseq_cont n).comp (continuous_id.add continuous_const)).continuousOn.integrableOn_Icc
    obtain ⟨v, hv_cont, hv_eq⟩ := exists_global_sl hms_nn hms_loc α β
    let un : ℝ → ℝ := fun y => v (y - a)
    let un' : ℝ → ℝ := fun y => β + 2 * ∫ z in a..y, seq n z * un z
    have hun_eq : ∀ y : ℝ, un y = α + β * (y - a) + 2 * ∫ z in a..y, (y - z) * seq n z * un z := fun y => by
      have hv1 := hv_eq (y - a)
      have hcomp := intervalIntegral.integral_comp_sub_right
        (fun z => (y - a - z) * mn_shift z * v z) a (a := a) (b := y)
      simp only [sub_self] at hcomp
      have hrew : (∫ z in (0 : ℝ)..(y - a), (y - a - z) * mn_shift z * v z) =
          ∫ z in a..y, (y - z) * seq n z * un z := by
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun z _ => ?_
        dsimp only [mn_shift, un]; rw [sub_add_cancel]; ring
      rw [← hrew]; simpa [un] using hv1
    have hun_cont : Continuous un := hv_cont.comp (continuous_id.sub continuous_const)
    have hun_ivp : IsSLIVP (seq n) a b α β un := ⟨hun_cont.continuousOn, fun y _ => hun_eq y⟩
    have hun_deriv : ∀ y, HasDerivAt un (un' y) y := fun y => by
      have hv_d := sl_global_hasDerivAt hms_loc hv_cont hv_eq (y - a)
      have hcomp : HasDerivAt un (β + 2 * ∫ z in (0 : ℝ)..(y - a), mn_shift z * v z) y := by
        have := hv_d.comp y ((hasDerivAt_id y).sub_const a)
        simpa [un, Function.comp_def] using this
      have hrew : (∫ z in (0 : ℝ)..(y - a), mn_shift z * v z) = ∫ z in a..y, seq n z * un z := by
        have h1 := intervalIntegral.integral_comp_sub_right (fun z => mn_shift z * v z) a (a := a) (b := y)
        simp only [sub_self] at h1
        rw [← h1]
        refine intervalIntegral.integral_congr fun z _ => ?_
        dsimp only [mn_shift, un]; rw [sub_add_cancel]
      rwa [hrew] at hcomp
    have hun'_deriv : ∀ y, HasDerivAt un' (2 * seq n y * un y) y := fun y => by
      have hc : Continuous (fun z => seq n z * un z) := (hseq_cont n).mul hun_cont
      have h1 := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) a y)
        (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
      exact ((h1.const_mul 2).const_add β).congr_deriv (by ring)
    exact ⟨un, un', hun_ivp, hun_deriv, hun'_deriv⟩
  choose un un' hun_ivp hun_deriv hun'_deriv using hex_un
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hfin_ae : ∀ᵐ ω ∂P, exitTime B x a b ω < ∞ := exitTime_lt_top_ae hB hB_meas hB_cont hxa hxb
  have hclk_ae := clock_finite_cont_strictMono_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hFK_n : ∀ n,
      (∫ ω, Real.exp (-clockCont B (seq n) x ω (exitTime B x a b ω).toNNReal) *
          un n (x + B (exitTime B x a b ω).toNNReal ω) ∂P) = un n x := by
    intro n
    have hcont2 : Continuous (fun z => 2 * seq n z * un n z) :=
      (continuous_const.mul (hseq_cont n)).mul (continuous_iff_continuousAt.mpr fun z => (hun_deriv n z).continuousAt)
    have hfk := feynman_kac_general_continuous hB hB_meas hB_cont (hseq_cont n) (hseq_nn n) hxa hxb
      (hun_deriv n) (hun'_deriv n) hcont2
    have hzero : ∀ ω, (∫ s in (0 : ℝ)..((exitTime B x a b ω).toNNReal : ℝ),
        Real.exp (-clockCont B (seq n) x ω s.toNNReal) *
          ((1 / 2 : ℝ) * (2 * seq n (x + B s.toNNReal ω) * un n (x + B s.toNNReal ω)) -
            seq n (x + B s.toNNReal ω) * un n (x + B s.toNNReal ω))) = 0 := fun ω => by
      have : ∀ s : ℝ, Real.exp (-clockCont B (seq n) x ω s.toNNReal) *
          ((1 / 2 : ℝ) * (2 * seq n (x + B s.toNNReal ω) * un n (x + B s.toNNReal ω)) -
            seq n (x + B s.toNNReal ω) * un n (x + B s.toNNReal ω)) = 0 := fun s => by ring
      simp_rw [this, intervalIntegral.integral_zero]
    simp_rw [hzero, integral_zero] at hfk
    linarith
  let δ : ℕ → ℝ := fun n => ∫ z in a..b, |seq n z - m z|
  let Lm : ℝ := ∫ z in a..b, m z
  let εu : ℕ → ℝ := fun n =>
    2 * Real.exp ((4 * (b - a) + 1) * (Lm + δ n)) * (2 * (b - a) * Mu * δ n)
  have hεu_tend : Tendsto εu atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * Real.exp ((4 * (b - a) + 1) * (Lm + δ n))) atTop
        (𝓝 (2 * Real.exp ((4 * (b - a) + 1) * (Lm + 0)))) :=
      ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.add hseq_tend).const_mul _)).const_mul 2
    have h2 : Tendsto (fun n => 2 * (b - a) * Mu * δ n) atTop (𝓝 0) := by
      simpa using hseq_tend.const_mul (2 * (b - a) * Mu)
    simpa [εu] using h1.mul h2
  have hun_dist : ∀ n, ∀ y ∈ Set.Icc a b, |un n y - u y| ≤ εu n := by
    intro n y hy
    have hdist := sl_ivp_dist_le hab.le (hseq_nn n) (hseq_cont n).continuousOn.integrableOn_Icc (hσ_loc a b)
      (hun_ivp n) hu_ivp hMu hMu_nn y hy
    have hL_le : (∫ z in a..b, seq n z) ≤ Lm + δ n := by
      have h1 : ∀ z, seq n z ≤ m z + |seq n z - m z| := fun z => by linarith [le_abs_self (seq n z - m z)]
      have hint_m : IntervalIntegrable m volume a b :=
        intervalIntegrable_on_sub (hσ_loc a b) (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
      have hint_abs : IntervalIntegrable (fun z => |seq n z - m z|) volume a b :=
        intervalIntegrable_on_sub (((hseq_cont n).continuousOn.integrableOn_Icc.sub (hσ_loc a b)).abs)
          (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le)
      calc (∫ z in a..b, seq n z) ≤ ∫ z in a..b, (m z + |seq n z - m z|) :=
            intervalIntegral.integral_mono_on hab.le ((hseq_cont n).intervalIntegrable a b)
              (hint_m.add hint_abs) fun z _ => h1 z
        _ = Lm + δ n := intervalIntegral.integral_add hint_m hint_abs
    simp only [sub_self, abs_zero, zero_mul, zero_add] at hdist
    have hK_nn : 0 ≤ 4 * (b - a) + 1 := by linarith
    have hfac_nn : 0 ≤ 2 * (b - a) * Mu * δ n :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hab.le fun _ _ => abs_nonneg _)
    calc |un n y - u y|
        ≤ 2 * Real.exp ((4 * (b - a) + 1) * ∫ z in a..b, seq n z) * (2 * (b - a) * Mu * δ n) := hdist
      _ ≤ 2 * Real.exp ((4 * (b - a) + 1) * (Lm + δ n)) * (2 * (b - a) * Mu * δ n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hL_le hK_nn)) zero_le_two)
            hfac_nn
  let τ : Ω → ℝ≥0 := fun ω => (exitTime B x a b ω).toNNReal
  have hXτ_meas : Measurable (fun ω => x + B (τ ω) ω) := by
    simpa [τ, Function.comp_def, Real.toNNReal_coe] using
      ((measurable_B_uncurry hB_meas hB_cont).comp
        ((NNReal.continuous_coe.measurable.comp
          (ENNReal.measurable_toNNReal.comp (measurable_exitTime hB_meas hB_cont x a b))).prodMk measurable_id)).const_add x
  let u_ext : ℝ → ℝ := fun y => u (max a (min b y))
  have hu_ext_cont : Continuous u_ext := by
    have hclamp : Continuous (fun y : ℝ => max a (min b y)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact hu_ivp.1.comp_continuous hclamp fun y =>
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hLHS_int : Integrable (fun ω => Real.exp (-(clock B σ x ω (τ ω)).toReal) * u (x + B (τ ω) ω)) P := by
    have hae_eq : (fun ω => Real.exp (-(clock B σ x ω (τ ω)).toReal) * u_ext (x + B (τ ω) ω)) =ᵐ[P]
        fun ω => Real.exp (-(clock B σ x ω (τ ω)).toReal) * u (x + B (τ ω) ω) := by
      filter_upwards [hB0_ae, hfin_ae] with ω hω0 hfin
      have h0 : a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
      have hIcc := exitTime_Icc_of_le hB_cont h0 (r := τ ω) (by dsimp only [τ]; rw [ENNReal.coe_toNNReal hfin.ne])
      dsimp only [u_ext]
      rw [min_eq_right hIcc.2, max_eq_right hIcc.1]
    have hm_ext : Measurable (fun ω => Real.exp (-(clock B σ x ω (τ ω)).toReal) * u_ext (x + B (τ ω) ω)) :=
      (Real.continuous_exp.measurable.comp
        (ENNReal.measurable_toReal.comp (measurable_clock_exitTime hB_meas hB_cont hσ_meas x a b)).neg).mul
        (hu_ext_cont.measurable.comp hXτ_meas)
    refine (Integrable.of_bound hm_ext.aestronglyMeasurable Mu (ae_of_all _ fun ω => ?_)).congr hae_eq
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-(clock B σ x ω (τ ω)).toReal) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    have hmem : max a (min b (x + B (τ ω) ω)) ∈ Set.Icc a b :=
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    calc _ ≤ 1 * Mu := mul_le_mul hexp1 (hMu _ hmem) (abs_nonneg _) zero_le_one
      _ = Mu := one_mul _
  have hLHS_n_int : ∀ n, Integrable (fun ω => Real.exp (-clockCont B (seq n) x ω (τ ω)) * un n (x + B (τ ω) ω)) P := by
    intro n
    have hun_cont : Continuous (un n) := continuous_iff_continuousAt.mpr fun z => (hun_deriv n z).continuousAt
    have hm_n : Measurable (fun ω => Real.exp (-clockCont B (seq n) x ω (τ ω)) * un n (x + B (τ ω) ω)) :=
      (Real.continuous_exp.measurable.comp
        (measurable_clockCont_exitTime hB_meas hB_cont (hseq_cont n) x a b).neg).mul
        (hun_cont.measurable.comp hXτ_meas)
    refine Integrable.of_bound hm_n.aestronglyMeasurable (Mu + εu n) ?_
    filter_upwards [hB0_ae, hfin_ae] with ω hω0 hfin
    have h0 : a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
    have hIcc := exitTime_Icc_of_le hB_cont h0 (r := τ ω) (by dsimp only [τ]; rw [ENNReal.coe_toNNReal hfin.ne])
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp1 : Real.exp (-clockCont B (seq n) x ω (τ ω)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (clockCont_nonneg (hseq_nn n) x ω _))
    have hub : |un n (x + B (τ ω) ω)| ≤ Mu + εu n := by
      calc |un n (x + B (τ ω) ω)|
          = |u (x + B (τ ω) ω) + (un n (x + B (τ ω) ω) - u (x + B (τ ω) ω))| := by ring_nf
        _ ≤ |u (x + B (τ ω) ω)| + |un n (x + B (τ ω) ω) - u (x + B (τ ω) ω)| := abs_add_le _ _
        _ ≤ Mu + εu n := add_le_add (hMu _ hIcc) (hun_dist n _ hIcc)
    calc _ ≤ 1 * (Mu + εu n) := mul_le_mul hexp1 hub (abs_nonneg _) zero_le_one
      _ = Mu + εu n := one_mul _
  let LHS : ℝ := ∫ ω, Real.exp (-(clock B σ x ω (τ ω)).toReal) * u (x + B (τ ω) ω) ∂P
  have hdiff_le : ∀ n, |un n x - LHS| ≤ εu n + Mu * (2 * (b - a) * δ n) := by
    intro n
    obtain ⟨_, hD_fin, hD_int, hD_le⟩ :=
      integral_occ_abs_sub_le hB hB_meas hB_cont hab hxa hxb (hseq_cont n).measurable hm_meas
        (hseq_cont n).continuousOn.integrableOn_Icc (hσ_loc a b)
    let D_e : Ω → ℝ≥0∞ := fun ω =>
      ∫⁻ s in Set.Icc (0 : ℝ) ((τ ω : ℝ)), ENNReal.ofReal |seq n (x + B s.toNNReal ω) - m (x + B s.toNNReal ω)|
    have hpt : ∀ᵐ ω ∂P,
        |Real.exp (-clockCont B (seq n) x ω (τ ω)) * un n (x + B (τ ω) ω) -
          Real.exp (-(clock B σ x ω (τ ω)).toReal) * u (x + B (τ ω) ω)| ≤
          εu n + Mu * (D_e ω).toReal := by
      filter_upwards [hB0_ae, hfin_ae, hclk_ae, hD_fin] with ω hω0 hfin hclk hDf
      have h0 : a ≤ x + B 0 ω ∧ x + B 0 ω ≤ b := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
      have hIcc := exitTime_Icc_of_le hB_cont h0 (r := τ ω) (by dsimp only [τ]; rw [ENNReal.coe_toNNReal hfin.ne])
      have hclk_int : IntegrableOn (fun s : ℝ => m (x + B s.toNNReal ω)) (Set.Icc (0 : ℝ) (τ ω : ℝ)) volume := by
        refine ⟨(hm_meas.comp (measurable_const.add ((hB_cont ω).measurable.comp continuous_real_toNNReal.measurable))).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hm_nn _)]
        exact hclk.1 (τ ω)
      have hseq_int : IntegrableOn (fun s : ℝ => seq n (x + B s.toNNReal ω)) (Set.Icc (0 : ℝ) (τ ω : ℝ)) volume :=
        ((hseq_cont n).comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))).continuousOn.integrableOn_Icc
      have hA_eq : (clock B σ x ω (τ ω)).toReal = ∫ s in Set.Icc (0 : ℝ) (τ ω : ℝ), m (x + B s.toNNReal ω) := by
        have h1 := ofReal_integral_eq_lintegral_ofReal hclk_int (ae_of_all _ fun _ => hm_nn _)
        have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) (τ ω : ℝ), m (x + B s.toNNReal ω) :=
          setIntegral_nonneg measurableSet_Icc fun _ _ => hm_nn _
        dsimp only [clock]
        rw [← h1, ENNReal.toReal_ofReal hnn]
      have hAn_eq : clockCont B (seq n) x ω (τ ω) = ∫ s in Set.Icc (0 : ℝ) (τ ω : ℝ), seq n (x + B s.toNNReal ω) := by
        dsimp only [clockCont]
        rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_Icc_eq_integral_Ioc]
      have hA_diff : |clockCont B (seq n) x ω (τ ω) - (clock B σ x ω (τ ω)).toReal| ≤ (D_e ω).toReal := by
        rw [hAn_eq, hA_eq, ← integral_sub hseq_int hclk_int]
        have h1 : |∫ s in Set.Icc (0 : ℝ) (τ ω : ℝ), (seq n (x + B s.toNNReal ω) - m (x + B s.toNNReal ω))| ≤
            ∫ s in Set.Icc (0 : ℝ) (τ ω : ℝ), |seq n (x + B s.toNNReal ω) - m (x + B s.toNNReal ω)| :=
          abs_integral_le_integral_abs
        have h2 : (∫ s in Set.Icc (0 : ℝ) (τ ω : ℝ), |seq n (x + B s.toNNReal ω) - m (x + B s.toNNReal ω)|) =
            (D_e ω).toReal := by
          have habs_i : IntegrableOn (fun s : ℝ => |seq n (x + B s.toNNReal ω) - m (x + B s.toNNReal ω)|)
              (Set.Icc (0 : ℝ) (τ ω : ℝ)) volume := (hseq_int.sub hclk_int).abs
          have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) (τ ω : ℝ), |seq n (x + B s.toNNReal ω) - m (x + B s.toNNReal ω)| :=
            setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
          dsimp only [D_e]
          rw [← ofReal_integral_eq_lintegral_ofReal habs_i (ae_of_all _ fun _ => abs_nonneg _),
            ENNReal.toReal_ofReal hnn]
        linarith
      have hsplit : Real.exp (-clockCont B (seq n) x ω (τ ω)) * un n (x + B (τ ω) ω) -
          Real.exp (-(clock B σ x ω (τ ω)).toReal) * u (x + B (τ ω) ω) =
          Real.exp (-clockCont B (seq n) x ω (τ ω)) * (un n (x + B (τ ω) ω) - u (x + B (τ ω) ω)) +
          (Real.exp (-clockCont B (seq n) x ω (τ ω)) - Real.exp (-(clock B σ x ω (τ ω)).toReal)) *
            u (x + B (τ ω) ω) := by ring
      rw [hsplit]
      have hexp1 : Real.exp (-clockCont B (seq n) x ω (τ ω)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (clockCont_nonneg (hseq_nn n) x ω _))
      have hb1 : |Real.exp (-clockCont B (seq n) x ω (τ ω)) * (un n (x + B (τ ω) ω) - u (x + B (τ ω) ω))| ≤ εu n := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc _ ≤ 1 * εu n := mul_le_mul hexp1 (hun_dist n _ hIcc) (abs_nonneg _) zero_le_one
          _ = εu n := one_mul _
      have hb2 : |(Real.exp (-clockCont B (seq n) x ω (τ ω)) - Real.exp (-(clock B σ x ω (τ ω)).toReal)) *
          u (x + B (τ ω) ω)| ≤ Mu * (D_e ω).toReal := by
        rw [abs_mul]
        have he := abs_exp_neg_sub_le (clockCont_nonneg (B := B) (hseq_nn n) x ω (τ ω))
          (ENNReal.toReal_nonneg (a := clock B σ x ω (τ ω)))
        calc _ ≤ (D_e ω).toReal * Mu :=
              mul_le_mul (le_trans he hA_diff) (hMu _ hIcc) (abs_nonneg _) ENNReal.toReal_nonneg
          _ = Mu * (D_e ω).toReal := mul_comm _ _
      exact le_trans (abs_add_le _ _) (add_le_add hb1 hb2)
    have hsub_eq : un n x - LHS =
        ∫ ω, (Real.exp (-clockCont B (seq n) x ω (τ ω)) * un n (x + B (τ ω) ω) -
          Real.exp (-(clock B σ x ω (τ ω)).toReal) * u (x + B (τ ω) ω)) ∂P := by
      rw [integral_sub (hLHS_n_int n) hLHS_int, hFK_n n]
    rw [hsub_eq]
    calc |∫ ω, (Real.exp (-clockCont B (seq n) x ω (τ ω)) * un n (x + B (τ ω) ω) -
            Real.exp (-(clock B σ x ω (τ ω)).toReal) * u (x + B (τ ω) ω)) ∂P|
        ≤ ∫ ω, |Real.exp (-clockCont B (seq n) x ω (τ ω)) * un n (x + B (τ ω) ω) -
            Real.exp (-(clock B σ x ω (τ ω)).toReal) * u (x + B (τ ω) ω)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (εu n + Mu * (D_e ω).toReal) ∂P :=
          integral_mono_ae ((hLHS_n_int n).sub hLHS_int).abs ((integrable_const _).add (hD_int.const_mul Mu)) hpt
      _ = εu n + Mu * ∫ ω, (D_e ω).toReal ∂P := by
          rw [integral_add (integrable_const _) (hD_int.const_mul Mu), integral_const, integral_const_mul]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          rfl
      _ ≤ εu n + Mu * (2 * (b - a) * δ n) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hD_le hMu_nn)
  have hbound_tend : Tendsto (fun n => εu n + (εu n + Mu * (2 * (b - a) * δ n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Mu * (2 * (b - a) * δ n)) atTop (𝓝 0) := by
      simpa using (hseq_tend.const_mul (2 * (b - a))).const_mul Mu
    simpa using hεu_tend.add (hεu_tend.add h1)
  have hle0 : |u x - LHS| ≤ 0 := by
    refine ge_of_tendsto hbound_tend (Filter.Eventually.of_forall fun n => ?_)
    calc |u x - LHS| = |(u x - un n x) + (un n x - LHS)| := by ring_nf
      _ ≤ |u x - un n x| + |un n x - LHS| := abs_add_le _ _
      _ = |un n x - u x| + |un n x - LHS| := by rw [abs_sub_comm]
      _ ≤ εu n + (εu n + Mu * (2 * (b - a) * δ n)) := add_le_add (hun_dist n x ⟨hxa, hxb⟩) (hdiff_le n)
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle0)).symm
lemma clock_tendsto_top_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun u : ℝ≥0 => clock B σ x ω u) atTop (𝓝 ∞) := by
  let m : ℝ → ℝ := fun y => (σ y ^ 2)⁻¹
  have hm_pos : ∀ y, 0 < m y := fun y => inv_pos.mpr (sq_pos_of_ne_zero (hσ_ne y))
  have hm_nn : ∀ y, 0 ≤ m y := fun y => (hm_pos y).le
  have hc_pos : 0 < min (∫ z in x..(x + 1), m z) (∫ z in (x - 1)..x, m z) :=
    lt_min (integral_pos_of_pos (by linarith) hm_pos (hσ_loc x (x + 1)))
      (integral_pos_of_pos (by linarith) hm_pos (hσ_loc (x - 1) x))
  let c : ℝ := min (∫ z in x..(x + 1), m z) (∫ z in (x - 1)..x, m z)
  let L : Ω → ℝ≥0∞ := fun ω => ⨆ k : ℕ, clock B σ x ω (k : ℝ≥0)
  have hL_meas : Measurable L :=
    Measurable.iSup fun k => (measurable_browFilt_clock hB_cont hσ_meas x (k : ℝ≥0)).mono (browFilt_le hB_meas _) le_rfl
  let Z : Ω → ℝ := fun ω => if L ω < ∞ then Real.exp (-(L ω).toReal) else 0
  have hZ_meas : Measurable Z :=
    Measurable.ite (measurableSet_lt hL_meas measurable_const)
      (Real.continuous_exp.measurable.comp (ENNReal.measurable_toReal.comp hL_meas).neg) measurable_const
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω => by dsimp only [Z]; split_ifs; exact (Real.exp_pos _).le; exact le_rfl
  have hZ_le1 : ∀ ω, Z ω ≤ 1 := fun ω => by
    dsimp only [Z]; split_ifs
    · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
    · exact zero_le_one
  have hZ_int : Integrable Z P :=
    Integrable.of_bound hZ_meas.aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω)]; exact hZ_le1 ω)
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hclk_ae := clock_finite_cont_strictMono_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hZ_bound : ∀ n : ℕ, (∫ ω, Z ω ∂P) ≤ 1 / (2 * ((n : ℝ) + 1) * c) := by
    intro n
    let R : ℝ := |x| + 2 + (n : ℝ)
    have hR_big : |x| + 1 < R := by dsimp only [R]; linarith
    have hR_pos : 0 < R := by linarith [abs_nonneg x]
    have hab : -R < R := by linarith
    have hxa : -R ≤ x := by linarith [neg_abs_le x]
    have hxb : x ≤ R := by linarith [le_abs_self x]
    obtain ⟨pP, hpP_sol, hpP_L, hpP_R, hpP_nn⟩ := exists_pPlus hab hm_nn (hσ_loc (-R) R)
    obtain ⟨pM, hpM_sol, hpM_L, hpM_R, hpM_nn⟩ := exists_pMinus hab hm_nn (hσ_loc (-R) R)
    let w : ℝ → ℝ := fun y => pP y + pM y
    have hw_sol : IsSLSolOn m (-R) R w := by
      obtain ⟨α1, β1, h1⟩ := hpP_sol
      obtain ⟨α2, β2, h2⟩ := hpM_sol
      exact ⟨α1 + α2, β1 + β2, sl_ivp_add hab.le (hσ_loc (-R) R) h1 h2⟩
    have hwL : w (-R) = 1 := by dsimp only [w]; rw [hpP_L, hpM_L]; ring
    have hwR : w R = 1 := by dsimp only [w]; rw [hpP_R, hpM_R]; ring
    have hw_nn : ∀ y ∈ Set.Icc (-R) R, 0 ≤ w y := fun y hy => add_nonneg (hpP_nn y hy).1 (hpM_nn y hy).1
    have hfk := feynman_kac_stopped hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc hab hxa hxb hw_sol
    have hfin_ae := exitTime_lt_top_ae hB hB_meas hB_cont hxa hxb
    have hfk_eq : (∫ ω, Real.exp (-(clock B σ x ω (exitTime B x (-R) R ω).toNNReal).toReal) ∂P) = w x := by
      rw [← hfk]
      refine integral_congr_ae ?_
      filter_upwards [hB0_ae, hfin_ae] with ω hω0 hfin
      have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
      rcases exitTime_boundary_of_lt_top hB_cont h0 hfin with hL' | hR'
      · rw [hL', hwL, mul_one]
      · rw [hR', hwR, mul_one]
    have hle_pt : ∀ᵐ ω ∂P, Z ω ≤ Real.exp (-(clock B σ x ω (exitTime B x (-R) R ω).toNNReal).toReal) := by
      filter_upwards [hclk_ae] with ω hclk
      dsimp only [Z]
      split_ifs with hLfin
      · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        have hclk_le : clock B σ x ω (exitTime B x (-R) R ω).toNNReal ≤ L ω := by
          let k0 : ℕ := Nat.ceil ((exitTime B x (-R) R ω).toNNReal : ℝ)
          have hle_k : (exitTime B x (-R) R ω).toNNReal ≤ (k0 : ℝ≥0) := by
            rw [← NNReal.coe_le_coe]; exact Nat.le_ceil _
          have hmono : clock B σ x ω (exitTime B x (-R) R ω).toNNReal ≤ clock B σ x ω (k0 : ℝ≥0) :=
            lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hle_k)) le_rfl) le_rfl
          exact le_trans hmono (le_iSup (fun k : ℕ => clock B σ x ω (k : ℝ≥0)) k0)
        exact ENNReal.toReal_mono hLfin.ne hclk_le
      · exact (Real.exp_pos _).le
    have hint_exp : Integrable (fun ω => Real.exp (-(clock B σ x ω (exitTime B x (-R) R ω).toNNReal).toReal)) P :=
      Integrable.of_bound
        (Real.continuous_exp.measurable.comp
          (ENNReal.measurable_toReal.comp (measurable_clock_exitTime hB_meas hB_cont hσ_meas x (-R) R)).neg).aestronglyMeasurable
        1 (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
    have hdecay := sl_wSym_decay hR_big hm_nn (hσ_loc (-R) R) hw_sol hwL hwR hw_nn
    have hwx_le : w x ≤ 1 / (2 * ((n : ℝ) + 1) * c) := by
      have hden : 0 < 2 * ((n : ℝ) + 1) * c := by positivity
      rw [le_div_iff₀ hden]
      have hRsub : R - |x| - 1 = (n : ℝ) + 1 := by dsimp only [R]; ring
      rw [hRsub] at hdecay
      exact hdecay
    calc (∫ ω, Z ω ∂P) ≤ ∫ ω, Real.exp (-(clock B σ x ω (exitTime B x (-R) R ω).toNNReal).toReal) ∂P :=
          integral_mono_ae hZ_int hint_exp hle_pt
      _ = w x := hfk_eq
      _ ≤ 1 / (2 * ((n : ℝ) + 1) * c) := hwx_le
  have htend0 : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1) * c)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => (1 / (2 * c)) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using h1.const_mul (1 / (2 * c))
    refine h2.congr fun n => by
      have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hc_pos.ne', hnp.ne']
  have hZ_int_zero : (∫ ω, Z ω ∂P) = 0 :=
    le_antisymm (ge_of_tendsto htend0 (Filter.Eventually.of_forall hZ_bound)) (integral_nonneg hZ_nn)
  have hZ_ae0 : Z =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hZ_nn) hZ_int).mp hZ_int_zero
  filter_upwards [hZ_ae0] with ω hZ0
  have hL_top : L ω = ∞ := by
    by_contra hne
    have hlt : L ω < ∞ := lt_top_iff_ne_top.mpr hne
    have hpos : 0 < Z ω := by dsimp only [Z]; rw [if_pos hlt]; exact Real.exp_pos _
    have h0 : Z ω = 0 := hZ0
    linarith
  have hclk_mono : Monotone (fun u : ℝ≥0 => clock B σ x ω u) := fun u v huv =>
    lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr huv)) le_rfl) le_rfl
  have hsup_top : (⨆ u : ℝ≥0, clock B σ x ω u) = ∞ := by
    apply le_antisymm le_top
    rw [← hL_top]
    exact iSup_le fun k => le_iSup (fun u : ℝ≥0 => clock B σ x ω u) (k : ℝ≥0)
  rw [← hsup_top]
  exact tendsto_atTop_iSup hclk_mono
abbrev timeChange {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (σ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  sInf {u : ℝ≥0 | (t : ℝ≥0∞) ≤ clock B σ x ω u}
lemma timeChange_properties_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ t, Measurable (B t))
    (hB_cont : ∀ ω, Continuous (fun t => B t ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) :
    ∀ᵐ ω ∂P,
      (∀ u : ℝ≥0, clock B σ x ω u < ∞) ∧
      (∀ t : ℝ≥0, clock B σ x ω (timeChange B σ x t ω) = (t : ℝ≥0∞)) ∧
      (∀ u : ℝ≥0, timeChange B σ x (clock B σ x ω u).toNNReal ω = u) ∧
      (∀ t u : ℝ≥0, timeChange B σ x t ω ≤ u ↔ (t : ℝ≥0∞) ≤ clock B σ x ω u) ∧
      timeChange B σ x 0 ω = 0 ∧
      StrictMono (fun t : ℝ≥0 => timeChange B σ x t ω) ∧
      Continuous (fun t : ℝ≥0 => timeChange B σ x t ω) := by
  have hclk := clock_finite_cont_strictMono_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have htop := clock_tendsto_top_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  filter_upwards [hclk, htop] with ω ⟨hfin, hcont, hstrict, h0⟩ hdiv
  let A : ℝ≥0 → ℝ := fun u => (clock B σ x ω u).toReal
  have hA_eq : ∀ u : ℝ≥0, clock B σ x ω u = ENNReal.ofReal (A u) := fun u =>
    (ENNReal.ofReal_toReal (hfin u).ne).symm
  have hA0 : A 0 = 0 := by simp [A, h0]
  have hA_top : Tendsto A atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    have hmem : Set.Ioi (ENNReal.ofReal (max b 0)) ∈ 𝓝 (∞ : ℝ≥0∞) :=
      Ioi_mem_nhds ENNReal.ofReal_lt_top
    obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (hdiv hmem)
    refine ⟨U, fun u hu => ?_⟩
    have hlt : ENNReal.ofReal (max b 0) < clock B σ x ω u := hU u hu
    have hle : max b 0 ≤ A u := by
      have h1 := ENNReal.toReal_mono (hfin u).ne hlt.le
      rw [ENNReal.toReal_ofReal (le_max_right b 0)] at h1
      exact h1
    exact le_trans (le_max_left b 0) hle
  have hbij : ∀ t : ℝ≥0, ∃ u : ℝ≥0, clock B σ x ω u = (t : ℝ≥0∞) := by
    intro t
    obtain ⟨U, hU⟩ := (Filter.tendsto_atTop_atTop.mp hA_top) (t : ℝ)
    have hU' : (t : ℝ) ≤ A U := hU U le_rfl
    have hmem : (t : ℝ) ∈ Set.Icc (A 0) (A U) := ⟨by rw [hA0]; exact NNReal.coe_nonneg t, hU'⟩
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ U) hcont.continuousOn hmem
    refine ⟨u, ?_⟩
    dsimp only at hu
    rw [hA_eq u]; dsimp only [A]; rw [hu, ENNReal.ofReal_coe_nnreal]
  have hclk_strict : StrictMono (fun u : ℝ≥0 => clock B σ x ω u) := fun u v huv => by
    dsimp only
    rw [hA_eq u, hA_eq v]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg (hstrict huv))).mpr (hstrict huv)
  have hTC_eq : ∀ t : ℝ≥0, clock B σ x ω (timeChange B σ x t ω) = (t : ℝ≥0∞) := by
    intro t
    obtain ⟨u, hu⟩ := hbij t
    have hset : {v : ℝ≥0 | (t : ℝ≥0∞) ≤ clock B σ x ω v} = Set.Ici u := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_Ici, ← hu]
      exact hclk_strict.le_iff_le
    have hinf : timeChange B σ x t ω = u := by
      dsimp only [timeChange]; rw [hset, csInf_Ici]
    rw [hinf, hu]
  have hTC_inv : ∀ u : ℝ≥0, timeChange B σ x (clock B σ x ω u).toNNReal ω = u := by
    intro u
    apply hclk_strict.injective
    dsimp only
    rw [hTC_eq, ENNReal.coe_toNNReal (hfin u).ne]
  have hTC_le : ∀ t u : ℝ≥0, timeChange B σ x t ω ≤ u ↔ (t : ℝ≥0∞) ≤ clock B σ x ω u := fun t u => by
    rw [← hTC_eq t]; exact hclk_strict.le_iff_le.symm
  have hTC0 : timeChange B σ x 0 ω = 0 := by
    have := hTC_inv 0; simpa [h0] using this
  have hTC_strict : StrictMono (fun t : ℝ≥0 => timeChange B σ x t ω) := fun s t hst => by
    by_contra hle
    push Not at hle
    have h1 : clock B σ x ω (timeChange B σ x t ω) ≤ clock B σ x ω (timeChange B σ x s ω) :=
      hclk_strict.monotone hle
    rw [hTC_eq t, hTC_eq s] at h1
    exact not_lt_of_ge (ENNReal.coe_le_coe.mp h1) hst
  have hTC_cont : Continuous (fun t : ℝ≥0 => timeChange B σ x t ω) := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [Metric.continuousAt_iff]
    intro ε hε
    let u0 : ℝ≥0 := timeChange B σ x t ω
    let uHi : ℝ≥0 := u0 + (ε / 2).toNNReal
    have huHi_gt : u0 < uHi := by
      dsimp only [uHi]
      have hpos : (0 : ℝ≥0) < (ε / 2).toNNReal := Real.toNNReal_pos.mpr (by linarith)
      exact lt_add_of_pos_right u0 hpos
    have hthi_gt : (t : ℝ) < A uHi := by
      have h1 : clock B σ x ω u0 < clock B σ x ω uHi := hclk_strict huHi_gt
      rw [hTC_eq t] at h1
      have h2 := hstrict huHi_gt
      have hAu0 : A u0 = (t : ℝ) := by dsimp only [A]; rw [hTC_eq t]; simp
      linarith
    by_cases hu0_zero : u0 = 0
    · refine ⟨A uHi - (t : ℝ), by linarith, fun s hs => ?_⟩
      have hst : (s : ℝ) < A uHi := by
        rw [NNReal.dist_eq, abs_lt] at hs; linarith
      have hs_lt : timeChange B σ x s ω < uHi := by
        by_contra hge; push Not at hge
        have h1 : A uHi ≤ A (timeChange B σ x s ω) := hstrict.monotone hge
        have h2 : A (timeChange B σ x s ω) = (s : ℝ) := by dsimp only [A]; rw [hTC_eq s]; simp
        linarith
      rw [NNReal.dist_eq, show (timeChange B σ x t ω : ℝ) = 0 by change (u0 : ℝ) = 0; rw [hu0_zero]; rfl,
        sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
      have hhi_val : (uHi : ℝ) = ε / 2 := by
        dsimp only [uHi]; rw [hu0_zero, zero_add, Real.coe_toNNReal _ (by linarith)]
      have hs_r : (timeChange B σ x s ω : ℝ) < (uHi : ℝ) := NNReal.coe_lt_coe.mpr hs_lt
      linarith
    · have hu0_pos : (0 : ℝ≥0) < u0 := pos_of_ne_zero hu0_zero
      let δu : ℝ≥0 := min (u0 / 2) ((ε / 2).toNNReal)
      have hδu_pos : (0 : ℝ≥0) < δu := lt_min (half_pos hu0_pos) (Real.toNNReal_pos.mpr (by linarith))
      let uLo : ℝ≥0 := u0 - δu
      have huLo_lt : uLo < u0 := tsub_lt_self hu0_pos hδu_pos
      have htlo_lt : A uLo < (t : ℝ) := by
        have h2 := hstrict huLo_lt
        have hAu0 : A u0 = (t : ℝ) := by dsimp only [A]; rw [hTC_eq t]; simp
        linarith
      let δ : ℝ := min (A uHi - (t : ℝ)) ((t : ℝ) - A uLo)
      refine ⟨δ, lt_min (by linarith) (by linarith), fun s hs => ?_⟩
      have hs_gt : A uLo < (s : ℝ) := by
        rw [NNReal.dist_eq, abs_lt] at hs; linarith [min_le_right (A uHi - (t : ℝ)) ((t : ℝ) - A uLo)]
      have hs_lt : (s : ℝ) < A uHi := by
        rw [NNReal.dist_eq, abs_lt] at hs; linarith [min_le_left (A uHi - (t : ℝ)) ((t : ℝ) - A uLo)]
      have hlt_hi : timeChange B σ x s ω < uHi := by
        by_contra hge; push Not at hge
        have h1 : A uHi ≤ A (timeChange B σ x s ω) := hstrict.monotone hge
        have h2 : A (timeChange B σ x s ω) = (s : ℝ) := by dsimp only [A]; rw [hTC_eq s]; simp
        linarith
      have hgt_lo : uLo < timeChange B σ x s ω := by
        by_contra hle; push Not at hle
        have h1 : A (timeChange B σ x s ω) ≤ A uLo := hstrict.monotone hle
        have h2 : A (timeChange B σ x s ω) = (s : ℝ) := by dsimp only [A]; rw [hTC_eq s]; simp
        linarith
      rw [NNReal.dist_eq, abs_lt]
      have h1 : (timeChange B σ x s ω : ℝ) < (u0 : ℝ) + ε / 2 := by
        have : (uHi : ℝ) = (u0 : ℝ) + ε / 2 := by
          dsimp only [uHi]; rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
        linarith [NNReal.coe_lt_coe.mpr hlt_hi]
      have h2 : (u0 : ℝ) - ε / 2 < (timeChange B σ x s ω : ℝ) := by
        have hδu_le1 : δu ≤ u0 := le_trans (min_le_left _ _) (half_le_self bot_le)
        have hδu_le2 : (δu : ℝ) ≤ ε / 2 := by
          calc (δu : ℝ) ≤ ((ε / 2).toNNReal : ℝ) := NNReal.coe_le_coe.mpr (min_le_right _ _)
            _ = ε / 2 := Real.coe_toNNReal _ (by linarith)
        have huLo_r : (uLo : ℝ) = (u0 : ℝ) - (δu : ℝ) := NNReal.coe_sub hδu_le1
        linarith [NNReal.coe_lt_coe.mpr hgt_lo]
      exact ⟨by linarith, by linarith⟩
  exact ⟨hfin, hTC_eq, hTC_inv, hTC_le, hTC0, hTC_strict, hTC_cont⟩
end
end M5
namespace M6
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open OMA.S_mo_228950
open M1
open M2
open M3
open M4
open M5
noncomputable section
open Classical in
def dyadicTimeStop {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (σ : ℝ → ℝ) (x : ℝ)
    (t M : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ≥0 :=
  if M = 0 then 0 else
    let N : ℕ := 2 ^ m
    let h : ℝ≥0 := M / (2 : ℝ≥0) ^ m
    let k : ℕ :=
      if hex : ∃ j ≤ N, (t : ℝ≥0∞) ≤ clock B σ x ω ((j : ℝ≥0) * h) then Nat.find hex else N
    (k : ℝ≥0) * h
lemma dyadicTimeStop_le_M {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (σ : ℝ → ℝ) (x : ℝ)
    (t M : ℝ≥0) (m : ℕ) (ω : Ω) :
    dyadicTimeStop B σ x t M m ω ≤ M := by
  classical
  dsimp only [dyadicTimeStop]
  split_ifs with hM hex
  · subst hM; exact le_rfl
  · have hNh : ((2 ^ m : ℕ) : ℝ≥0) * (M / (2 : ℝ≥0) ^ m) = M := by
      push_cast; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
    calc ((Nat.find hex : ℕ) : ℝ≥0) * (M / (2 : ℝ≥0) ^ m)
        ≤ ((2 ^ m : ℕ) : ℝ≥0) * (M / (2 : ℝ≥0) ^ m) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.find_spec hex).1) bot_le
      _ = M := hNh
  · have hNh : ((2 ^ m : ℕ) : ℝ≥0) * (M / (2 : ℝ≥0) ^ m) = M := by
      push_cast; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
    exact hNh.le
lemma dyadicTimeStop_mono_t {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (σ : ℝ → ℝ) (x : ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) (M : ℝ≥0) (m : ℕ) (ω : Ω) :
    dyadicTimeStop B σ x s M m ω ≤ dyadicTimeStop B σ x t M m ω := by
  classical
  by_cases hM : M = 0
  · simp [dyadicTimeStop, hM]
  · dsimp only [dyadicTimeStop]
    rw [if_neg hM, if_neg hM]
    by_cases hex_s : ∃ j : ℕ, j ≤ 2 ^ m ∧ (s : ℝ≥0∞) ≤ clock B σ x ω ((j : ℝ≥0) * (M / (2 : ℝ≥0) ^ m))
    · by_cases hex_t : ∃ j : ℕ, j ≤ 2 ^ m ∧ (t : ℝ≥0∞) ≤ clock B σ x ω ((j : ℝ≥0) * (M / (2 : ℝ≥0) ^ m))
      · rw [dif_pos hex_s, dif_pos hex_t]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) bot_le
        exact Nat.find_min' hex_s ⟨(Nat.find_spec hex_t).1, le_trans (ENNReal.coe_le_coe.mpr hst) (Nat.find_spec hex_t).2⟩
      · rw [dif_pos hex_s, dif_neg hex_t]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.find_spec hex_s).1) bot_le
    · by_cases hex_t : ∃ j : ℕ, j ≤ 2 ^ m ∧ (t : ℝ≥0∞) ≤ clock B σ x ω ((j : ℝ≥0) * (M / (2 : ℝ≥0) ^ m))
      · exfalso
        obtain ⟨j, hj, hclk⟩ := hex_t
        exact hex_s ⟨j, hj, le_trans (ENNReal.coe_le_coe.mpr hst) hclk⟩
      · rw [dif_neg hex_s, dif_neg hex_t]
lemma measurableSet_dyadicTimeStop_le {Ω : Type*} {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) (hσ_meas : Measurable σ)
    (x : ℝ) (t M : ℝ≥0) (m : ℕ) (u : ℝ≥0) :
    @MeasurableSet Ω (browFilt B u) {ω | dyadicTimeStop B σ x t M m ω ≤ u} := by
  classical
  by_cases hM : M = 0
  · have : {ω | dyadicTimeStop B σ x t M m ω ≤ u} = Set.univ :=
      Set.eq_univ_of_forall fun ω => by simp [dyadicTimeStop, hM]
    rw [this]; exact MeasurableSet.univ
  · by_cases hMu : M ≤ u
    · have : {ω | dyadicTimeStop B σ x t M m ω ≤ u} = Set.univ :=
        Set.eq_univ_of_forall fun ω => le_trans (dyadicTimeStop_le_M B σ x t M m ω) hMu
      rw [this]; exact MeasurableSet.univ
    · push Not at hMu
      let N : ℕ := 2 ^ m
      let h : ℝ≥0 := M / (2 : ℝ≥0) ^ m
      have hh_pos : (0 : ℝ≥0) < h := div_pos (pos_of_ne_zero hM) (pow_pos two_pos m)
      have hNh : (N : ℝ≥0) * h = M := by
        dsimp only [N, h]; push_cast; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
      let k : ℕ := ⌊(u : ℝ) / (h : ℝ)⌋₊
      have hk_le_u : (k : ℝ≥0) * h ≤ u := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
        exact (le_div_iff₀ (NNReal.coe_pos.mpr hh_pos)).mp
          (Nat.floor_le (div_nonneg (NNReal.coe_nonneg u) (NNReal.coe_pos.mpr hh_pos).le))
      have hk_lt_N : k < N := by
        by_contra hge; push Not at hge
        have hMle : M ≤ (k : ℝ≥0) * h := hNh ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) bot_le
        exact not_lt_of_ge (le_trans hMle hk_le_u) hMu
      have hle_iff : ∀ j : ℕ, (j : ℝ≥0) * h ≤ u ↔ j ≤ k := fun j => by
        constructor
        · intro hj
          have hj' : (j : ℝ) ≤ (u : ℝ) / (h : ℝ) :=
            (le_div_iff₀ (NNReal.coe_pos.mpr hh_pos)).mpr (by exact_mod_cast hj)
          exact Nat.le_floor hj'
        · intro hj
          exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) bot_le) hk_le_u
      have hset_eq : {ω | dyadicTimeStop B σ x t M m ω ≤ u} =
          {ω | (t : ℝ≥0∞) ≤ clock B σ x ω ((k : ℝ≥0) * h)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, dyadicTimeStop, if_neg hM]
        split_ifs with hex
        · change (Nat.find hex : ℝ≥0) * h ≤ u ↔ _
          rw [hle_iff]
          constructor
          · intro hfind_le
            have hclk_mono : clock B σ x ω ((Nat.find hex : ℝ≥0) * h) ≤ clock B σ x ω ((k : ℝ≥0) * h) :=
              lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right
                (NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfind_le) bot_le))) le_rfl) le_rfl
            exact le_trans (Nat.find_spec hex).2 hclk_mono
          · intro htk
            exact Nat.find_min' hex ⟨hk_lt_N.le, htk⟩
        · change (N : ℝ≥0) * h ≤ u ↔ _
          constructor
          · intro hNu; exact absurd ((hle_iff N).mp hNu) (not_le.mpr hk_lt_N)
          · intro htk; exact absurd ⟨k, hk_lt_N.le, htk⟩ hex
      rw [hset_eq]
      have hm_clk : @Measurable Ω ℝ≥0∞ (browFilt B u) _ (fun ω => clock B σ x ω ((k : ℝ≥0) * h)) :=
        (measurable_browFilt_clock hB_cont hσ_meas x ((k : ℝ≥0) * h)).mono (browFilt_mono hk_le_u) le_rfl
      exact hm_clk measurableSet_Ici
lemma measurable_dyadicTimeStop {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB_meas : ∀ r, Measurable (B r)) (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (x : ℝ) (t M : ℝ≥0) (m : ℕ) :
    Measurable (dyadicTimeStop B σ x t M m) :=
  measurable_of_Iic fun u => browFilt_le hB_meas u _ (measurableSet_dyadicTimeStop_le hB_cont hσ_meas x t M m u)
lemma dyadicTimeStop_bounds_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ r, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ (t M : ℝ≥0) (m : ℕ),
      min M (timeChange B σ x t ω) ≤ dyadicTimeStop B σ x t M m ω ∧
      (dyadicTimeStop B σ x t M m ω : ℝ) ≤ (min M (timeChange B σ x t ω) : ℝ) + (M : ℝ) / (2 : ℝ) ^ m := by
  classical
  filter_upwards [timeChange_properties_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x] with ω htc
  intro t M m
  by_cases hM : M = 0
  · subst hM; simp [dyadicTimeStop]
  · let N : ℕ := 2 ^ m
    let h : ℝ≥0 := M / (2 : ℝ≥0) ^ m
    have hNh : (N : ℝ≥0) * h = M := by
      dsimp only [N, h]; push_cast; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
    have hh_r : (h : ℝ) = (M : ℝ) / (2 : ℝ) ^ m := by dsimp only [h]; push_cast; rfl
    dsimp only [dyadicTimeStop]
    rw [if_neg hM]
    split_ifs with hex
    · change min M (timeChange B σ x t ω) ≤ (Nat.find hex : ℝ≥0) * h ∧
        (((Nat.find hex : ℝ≥0) * h : ℝ≥0) : ℝ) ≤ (min M (timeChange B σ x t ω) : ℝ) + (M : ℝ) / (2 : ℝ) ^ m
      refine ⟨?_, ?_⟩
      · have hle_tc : timeChange B σ x t ω ≤ (Nat.find hex : ℝ≥0) * h :=
          (htc.2.2.2.1 t _).mpr (Nat.find_spec hex).2
        exact le_trans (min_le_right _ _) hle_tc
      · cases hk : Nat.find hex with
        | zero => simp; positivity
        | succ j =>
            have hj_lt : j < Nat.find hex := by omega
            have hj_le_N : j ≤ N := le_trans hj_lt.le (Nat.find_spec hex).1
            have hnot : ¬ ((t : ℝ≥0∞) ≤ clock B σ x ω ((j : ℝ≥0) * h)) := fun htk =>
              Nat.find_min hex hj_lt ⟨hj_le_N, htk⟩
            have hj_lt_tc : (j : ℝ≥0) * h < timeChange B σ x t ω := by
              by_contra hge; push Not at hge
              exact hnot ((htc.2.2.2.1 t _).mp hge)
            have hj_le_M : (j : ℝ≥0) * h ≤ M := hNh ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj_le_N) bot_le
            have hj_le_min : (j : ℝ≥0) * h ≤ min M (timeChange B σ x t ω) := le_min hj_le_M hj_lt_tc.le
            have hcast : (((j + 1 : ℕ) : ℝ≥0) * h : ℝ≥0) = (j : ℝ≥0) * h + h := by push_cast; ring
            rw [hcast, NNReal.coe_add, ← NNReal.coe_min, hh_r]
            linarith [NNReal.coe_le_coe.mpr hj_le_min]
    · change min M (timeChange B σ x t ω) ≤ (N : ℝ≥0) * h ∧
        (((N : ℝ≥0) * h : ℝ≥0) : ℝ) ≤ (min M (timeChange B σ x t ω) : ℝ) + (M : ℝ) / (2 : ℝ) ^ m
      rw [hNh]
      refine ⟨min_le_left _ _, ?_⟩
      have hnotM : ¬ ((t : ℝ≥0∞) ≤ clock B σ x ω M) := fun htk =>
        hex ⟨N, le_rfl, by rw [show ((N : ℕ) : ℝ≥0) * (M / (2 : ℝ≥0) ^ m) = M from hNh]; exact htk⟩
      have hM_lt : M < timeChange B σ x t ω := by
        by_contra hge; push Not at hge
        exact hnotM ((htc.2.2.2.1 t M).mp hge)
      rw [← NNReal.coe_min, min_eq_left hM_lt.le]
      linarith [div_nonneg (NNReal.coe_nonneg M) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)]
lemma dyadicTimeStop_tendsto_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ r, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) :
    ∀ᵐ ω ∂P, ∀ (t M : ℝ≥0),
      Tendsto (fun m : ℕ => dyadicTimeStop B σ x t M m ω) atTop (𝓝 (min M (timeChange B σ x t ω))) := by
  filter_upwards [dyadicTimeStop_bounds_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x] with ω hbd
  intro t M
  rw [← NNReal.tendsto_coe]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by
      have h0 : Tendsto (fun m : ℕ => (M : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul (M : ℝ)
      simpa [one_div, inv_pow, div_eq_mul_inv] using tendsto_const_nhds.add h0)
    (fun m => NNReal.coe_le_coe.mpr (hbd t M m).1)
    (fun m => (hbd t M m).2)
lemma aemeasurable_timeChange {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ r, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) (t : ℝ≥0) :
    AEMeasurable (timeChange B σ x t) P := by
  let diag : ℕ → Ω → ℝ≥0 := fun m ω => dyadicTimeStop B σ x t (m : ℝ≥0) m ω
  have hdiag_m : ∀ m, AEMeasurable (diag m) P := fun m =>
    (measurable_dyadicTimeStop hB_meas hB_cont hσ_meas x t (m : ℝ≥0) m).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae atTop hdiag_m ?_
  filter_upwards [dyadicTimeStop_bounds_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x] with ω hbd
  rw [← NNReal.tendsto_coe]
  have hgeom : Tendsto (fun m : ℕ => (m : ℝ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
    have hpow : Tendsto (fun m : ℕ => ((m : ℝ) : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      have h2 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
      refine h2.congr fun m => by simp [inv_pow, div_eq_mul_inv]
    refine hpow.congr fun m => by simp [inv_pow, div_eq_mul_inv]
  have hev_min : ∀ᶠ m : ℕ in atTop, min (m : ℝ≥0) (timeChange B σ x t ω) = timeChange B σ x t ω := by
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil (timeChange B σ x t ω : ℝ), fun m hm => ?_⟩
    exact min_eq_right (by rw [← NNReal.coe_le_coe]; exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hm))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hgeom)
    (hev_min.mono fun m hm => by
      have h1 := (hbd t (m : ℝ≥0) m).1; rw [hm] at h1; exact NNReal.coe_le_coe.mpr h1)
    (hev_min.mono fun m hm => by
      have h2 := (hbd t (m : ℝ≥0) m).2; rw [← NNReal.coe_min, hm] at h2; simpa [diag] using h2)
lemma aestronglyMeasurable_diffusion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ r, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) (t : ℝ≥0) :
    AEStronglyMeasurable (diffusion B σ x t) P := by
  have htc := aemeasurable_timeChange hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x t
  have hB_ae : AEMeasurable (fun ω => x + B (timeChange B σ x t ω) ω) P := by
    have h1 := (measurable_B_uncurry hB_meas hB_cont).comp_aemeasurable
      ((NNReal.continuous_coe.measurable.comp_aemeasurable htc).prodMk aemeasurable_id)
    simpa [Function.comp_def, Real.toNNReal_coe] using h1.const_add x
  exact hB_ae.aestronglyMeasurable
lemma integrable_diffusion_linear_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ r, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) :
    ∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧
      ∀ t : ℝ≥0, Integrable (diffusion B σ x t) P ∧
        (∫ ω, |diffusion B σ x t ω| ∂P) ≤ K1 + K2 * (t : ℝ) := by
  let m : ℝ → ℝ := fun y => (σ y ^ 2)⁻¹
  have hm_pos : ∀ y, 0 < m y := fun y => inv_pos.mpr (sq_pos_of_ne_zero (hσ_ne y))
  have hm_nn : ∀ y, 0 ≤ m y := fun y => (hm_pos y).le
  have hm_meas : Measurable m := (hσ_meas.pow_const 2).inv
  have hex_k : ∃ k : ℕ, 0 < volume {y ∈ Set.Icc (-1 : ℝ) 1 | 1 / ((k : ℝ) + 1) ≤ m y} := by
    by_contra hno
    push Not at hno
    have hnull : ∀ k : ℕ, volume {y ∈ Set.Icc (-1 : ℝ) 1 | 1 / ((k : ℝ) + 1) ≤ m y} = 0 :=
      fun k => le_antisymm (hno k) bot_le
    have hunion : Set.Icc (-1 : ℝ) 1 = ⋃ k : ℕ, {y ∈ Set.Icc (-1 : ℝ) 1 | 1 / ((k : ℝ) + 1) ≤ m y} := by
      ext y; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hy
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / m y)
        refine ⟨k, hy, ?_⟩
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have h1 : 1 < (k : ℝ) * m y := (div_lt_iff₀ (hm_pos y)).mp hk
        nlinarith [hm_pos y]
      · rintro ⟨_, hy, _⟩; exact hy
    have hvol0 : volume (Set.Icc (-1 : ℝ) 1) = 0 := by
      rw [hunion]; exact measure_iUnion_null hnull
    rw [Real.volume_Icc] at hvol0
    have h2 : (ENNReal.ofReal (1 - (-1 : ℝ))) = 0 := hvol0
    norm_num at h2
  obtain ⟨k0, hk0⟩ := hex_k
  let δ : ℝ := 1 / ((k0 : ℝ) + 1)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let E : Set ℝ := {y ∈ Set.Icc (-1 : ℝ) 1 | δ ≤ m y}
  have hE_meas : MeasurableSet E := measurableSet_Icc.inter (measurableSet_le measurable_const hm_meas)
  have hE_sub : E ⊆ Set.Icc (-1 : ℝ) 1 := fun _ hy => hy.1
  have hE_lt_top : volume E < ∞ := lt_of_le_of_lt (measure_mono hE_sub) (by simp [Real.volume_Icc])
  let μE : ℝ := (volume E).toReal
  have hμE_pos : 0 < μE := ENNReal.toReal_pos hk0.ne' hE_lt_top.ne
  refine ⟨3 * |x| + 4, 1 / (μE * δ), by positivity, by positivity, fun t => ?_⟩
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have htc_ae := timeChange_properties_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hclk_ae := clock_finite_cont_strictMono_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hdy_bd := dyadicTimeStop_bounds_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hdy_tend := dyadicTimeStop_tendsto_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hbound_R : ∀ R : ℝ, max |x| 1 < R →
      (∫ ω, |x + B (min (timeChange B σ x t ω) (exitTime B x (-R) R ω).toNNReal) ω| ∂P) ≤
        3 * |x| + 4 + (1 / (μE * δ)) * (t : ℝ) := by
    intro R hR
    have hR_pos : 0 < R := lt_of_le_of_lt (le_trans zero_le_one (le_max_right |x| 1)) hR
    have hR_gt1 : 1 < R := lt_of_le_of_lt (le_max_right |x| 1) hR
    have hxa : -R ≤ x := by linarith [neg_abs_le x, le_max_left |x| 1]
    have hxb : x ≤ R := by linarith [le_abs_self x, le_max_left |x| 1]
    have hab : -R < R := by linarith
    let indE : ℝ → ℝ := Set.indicator E (fun _ => (1 : ℝ))
    have hindE_meas : Measurable indE := measurable_const.indicator hE_meas
    have hindE_int : IntegrableOn indE (Set.Icc (-R) R) volume :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Icc])).indicator hE_meas
    have hindE_nn : ∀ y, 0 ≤ indE y := fun y => by
      dsimp only [indE]; by_cases hy : y ∈ E
      · rw [Set.indicator_of_mem hy]; exact zero_le_one
      · rw [Set.indicator_of_notMem hy]
    let φ : ℝ → ℝ := fun y => -y + (2 / μE) * ∫ z in (-R)..y, (y - z) * indE z
    have hE_sub_R : E ⊆ Set.Icc (-R) R := hE_sub.trans (Set.Icc_subset_Icc (by linarith) (by linarith))
    have hφ_bounds : ∀ y ∈ Set.Icc (-R) R, |y| - 2 ≤ φ y ∧ φ y ≤ 3 * |y| + 2 := by
      intro y hy
      have hi_ker : IntegrableOn (fun z => (y - z) * indE z) (Set.Icc (-R) y) volume :=
        (hindE_int.mono_set (Set.Icc_subset_Icc_right hy.2)).continuousOn_mul (continuous_const.sub continuous_id).continuousOn isCompact_Icc
      have hI_nn : 0 ≤ ∫ z in (-R)..y, (y - z) * indE z :=
        intervalIntegral.integral_nonneg hy.1 fun z hz => mul_nonneg (sub_nonneg.mpr hz.2) (hindE_nn z)
      have hI_ub : (∫ z in (-R)..y, (y - z) * indE z) ≤ (|y| + 1) * μE := by
        have hi_ind : IntervalIntegrable indE volume (-R) R :=
          intervalIntegrable_on_sub hindE_int ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
        have hi_y : IntervalIntegrable (fun z => (|y| + 1) * indE z) volume (-R) y :=
          (intervalIntegrable_on_sub hindE_int ⟨le_rfl, hab.le⟩ hy).const_mul (|y| + 1)
        have h1 : (∫ z in (-R)..y, (y - z) * indE z) ≤ ∫ z in (-R)..y, (|y| + 1) * indE z := by
          refine intervalIntegral.integral_mono_on hy.1
            (intervalIntegrable_on_sub hi_ker ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩) hi_y fun z _ => ?_
          dsimp only [indE]
          by_cases hz : z ∈ E
          · rw [Set.indicator_of_mem hz, mul_one, mul_one]
            have hz1 := (hE_sub hz).1
            linarith [le_abs_self y]
          · rw [Set.indicator_of_notMem hz, mul_zero, mul_zero]
        have h2 : (∫ z in (-R)..y, indE z) ≤ ∫ z in (-R)..R, indE z := by
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_on_sub hindE_int ⟨le_rfl, hab.le⟩ hy)
            (intervalIntegrable_on_sub hindE_int hy ⟨hab.le, le_rfl⟩)
          have hnn2 : 0 ≤ ∫ z in y..R, indE z := intervalIntegral.integral_nonneg hy.2 fun _ _ => hindE_nn _
          linarith
        have hIntE : (∫ z in (-R)..R, indE z) = μE := by
          rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
            setIntegral_indicator hE_meas, Set.inter_eq_right.mpr hE_sub_R, setIntegral_const, smul_eq_mul, mul_one]
          rfl
        rw [intervalIntegral.integral_const_mul] at h1
        calc (∫ z in (-R)..y, (y - z) * indE z) ≤ (|y| + 1) * ∫ z in (-R)..y, indE z := h1
          _ ≤ (|y| + 1) * μE := mul_le_mul_of_nonneg_left (hIntE ▸ h2) (by positivity)
      have hub : φ y ≤ 3 * |y| + 2 := by
        dsimp only [φ]
        have hmul : (2 / μE) * ((|y| + 1) * μE) = 2 * |y| + 2 := by field_simp [hμE_pos.ne']
        have h2 := mul_le_mul_of_nonneg_left hI_ub (div_nonneg zero_le_two hμE_pos.le)
        linarith [neg_abs_le y]
      have hlb : |y| - 2 ≤ φ y := by
        by_cases hy1 : 1 ≤ y
        · have hsub1 : E ⊆ Set.Icc (-R) y := hE_sub.trans (Set.Icc_subset_Icc (by linarith) hy1)
          have hI_lb : (y - 1) * μE ≤ ∫ z in (-R)..y, (y - z) * indE z := by
            have hi_y : IntervalIntegrable (fun z => (y - 1) * indE z) volume (-R) y :=
              (intervalIntegrable_on_sub hindE_int ⟨le_rfl, hab.le⟩ hy).const_mul (y - 1)
            have h1 : (∫ z in (-R)..y, (y - 1) * indE z) ≤ ∫ z in (-R)..y, (y - z) * indE z := by
              refine intervalIntegral.integral_mono_on hy.1 hi_y
                (intervalIntegrable_on_sub hi_ker ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩) fun z _ => ?_
              dsimp only [indE]
              by_cases hz : z ∈ E
              · rw [Set.indicator_of_mem hz, mul_one, mul_one]; linarith [(hE_sub hz).2]
              · rw [Set.indicator_of_notMem hz, mul_zero, mul_zero]
            have hIntEy : (∫ z in (-R)..y, indE z) = μE := by
              rw [intervalIntegral.integral_of_le hy.1, ← integral_Icc_eq_integral_Ioc,
                setIntegral_indicator hE_meas, Set.inter_eq_right.mpr hsub1, setIntegral_const, smul_eq_mul, mul_one]
              rfl
            rw [intervalIntegral.integral_const_mul, hIntEy] at h1
            exact h1
          have hmul : (2 / μE) * ((y - 1) * μE) = 2 * y - 2 := by field_simp [hμE_pos.ne']
          have h2 := mul_le_mul_of_nonneg_left hI_lb (div_nonneg zero_le_two hμE_pos.le)
          rw [abs_of_nonneg (by linarith : 0 ≤ y)]
          dsimp only [φ]; linarith
        · push Not at hy1
          dsimp only [φ]
          have hmul_nn : 0 ≤ (2 / μE) * ∫ z in (-R)..y, (y - z) * indE z :=
            mul_nonneg (div_nonneg zero_le_two hμE_pos.le) hI_nn
          rcases le_total 0 y with hy0 | hy0
          · rw [abs_of_nonneg hy0]; linarith
          · rw [abs_of_nonpos hy0]; linarith
      exact ⟨hlb, hub⟩
    obtain ⟨ρ, hρ_cont, hρ_nn, hρ_tend⟩ := exists_continuous_nonneg_approx_L1 hab.le hindE_nn hindE_int
    have hbound_Mm : ∀ (M : ℝ≥0) (m : ℕ),
        (∫ ω, |x + B (min (dyadicTimeStop B σ x t M m ω) (stoppedExit B x (-R) R M ω)) ω| ∂P) ≤
          3 * |x| + 4 + (1 / (μE * δ)) * (t : ℝ) + (1 / μE) * ((M : ℝ) / (2 : ℝ) ^ m) := by
      intro M m
      let τm : Ω → ℝ≥0 := fun ω => min (dyadicTimeStop B σ x t M m ω) (stoppedExit B x (-R) R M ω)
      have hτm_M : ∀ ω, τm ω ≤ M := fun ω => le_trans (min_le_right _ _) (stoppedExit_le B x (-R) R M ω)
      have hτm_st : ∀ u : ℝ≥0, @MeasurableSet Ω (browFilt B u) {ω | τm ω ≤ u} := fun u => by
        have hset : {ω | τm ω ≤ u} =
            {ω | dyadicTimeStop B σ x t M m ω ≤ u} ∪ {ω | stoppedExit B x (-R) R M ω ≤ u} := by
          ext ω; simp [τm]
        rw [hset]
        exact (measurableSet_dyadicTimeStop_le hB_cont hσ_meas x t M m u).union
          (measurableSet_stoppedExit_le hB_cont x (-R) R M u)
      have hτm_exit : ∀ ω, (τm ω : ℝ≥0∞) ≤ exitTime B x (-R) R ω := fun ω =>
        le_trans (ENNReal.coe_le_coe.mpr (min_le_right _ _)) (by rw [coe_stoppedExit]; exact min_le_right _ _)
      have hτm_meas : Measurable τm :=
        measurable_of_Iic fun u => browFilt_le hB_meas u _ (hτm_st u)
      have hXτm_meas : Measurable (fun ω => x + B (τm ω) ω) := by
        simpa [Function.comp_def, Real.toNNReal_coe] using
          ((measurable_B_uncurry hB_meas hB_cont).comp
            ((NNReal.continuous_coe.measurable.comp hτm_meas).prodMk measurable_id)).const_add x
      have hstep_n : ∀ n : ℕ,
          (∫ ω, φ (x + B (τm ω) ω) ∂P) - φ x ≤
            (1 / μE) * ((t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m) +
            ((4 * R / μE) + (4 * R / μE) + (4 * R / μE)) * ∫ z in (-R)..R, |ρ n z - indE z| := by
        intro n
        let φn : ℝ → ℝ := fun y => -y + (2 / μE) * ∫ z in (-R)..y, (y - z) * ρ n z
        let φn' : ℝ → ℝ := fun y => -1 + (2 / μE) * ∫ z in (-R)..y, ρ n z
        let φn'' : ℝ → ℝ := fun y => (2 / μE) * ρ n y
        have hφn_deriv : ∀ y, HasDerivAt φn (φn' y) y := fun y => by
          have hI_eq : (fun u : ℝ => ∫ z in (-R)..u, (u - z) * ρ n z) =
              fun u : ℝ => ∫ v in (-R)..u, ∫ z in (-R)..v, ρ n z :=
            funext fun u => (integral_integral_eq_integral_sub_mul_continuous (hρ_cont n) (-R) u).symm
          have hprim_cont : Continuous (fun v : ℝ => ∫ z in (-R)..v, ρ n z) :=
            intervalIntegral.continuous_primitive (fun c d => (hρ_cont n).intervalIntegrable c d) (-R)
          have hI_d : HasDerivAt (fun u : ℝ => ∫ z in (-R)..u, (u - z) * ρ n z) (∫ z in (-R)..y, ρ n z) y := by
            rw [hI_eq]
            exact intervalIntegral.integral_hasDerivAt_right (hprim_cont.intervalIntegrable (-R) y)
              (hprim_cont.stronglyMeasurableAtFilter _ _) hprim_cont.continuousAt
          exact ((hasDerivAt_id y).neg.add (hI_d.const_mul (2 / μE)))
        have hφn'_deriv : ∀ y, HasDerivAt φn' (φn'' y) y := fun y => by
          have hI_d : HasDerivAt (fun u : ℝ => ∫ z in (-R)..u, ρ n z) (ρ n y) y :=
            intervalIntegral.integral_hasDerivAt_right ((hρ_cont n).intervalIntegrable (-R) y)
              ((hρ_cont n).stronglyMeasurableAtFilter _ _) (hρ_cont n).continuousAt
          exact ((hI_d.const_mul (2 / μE)).const_add (-1))
        have hdyn := dynkin_C2_at_stopping_time hB hB_meas hB_cont hxa hxb M hτm_M hτm_st hτm_exit
          hφn_deriv hφn'_deriv (continuous_const.mul (hρ_cont n))
        have hφ_dist : ∀ y ∈ Set.Icc (-R) R, |φn y - φ y| ≤ (4 * R / μE) * ∫ z in (-R)..R, |ρ n z - indE z| := by
          intro y hy
          have hsub : φn y - φ y = (2 / μE) * ∫ z in (-R)..y, (y - z) * (ρ n z - indE z) := by
            dsimp only [φn, φ]
            have hi1 : IntervalIntegrable (fun z => (y - z) * ρ n z) volume (-R) y :=
              ((continuous_const.sub continuous_id).mul (hρ_cont n)).intervalIntegrable _ _
            have hi2 : IntervalIntegrable (fun z => (y - z) * indE z) volume (-R) y :=
              intervalIntegrable_on_sub
                ((hindE_int.mono_set (Set.Icc_subset_Icc_right hy.2)).continuousOn_mul
                  (continuous_const.sub continuous_id).continuousOn isCompact_Icc) ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩
            have h := intervalIntegral.integral_sub hi1 hi2
            have heq : (fun z => (y - z) * ρ n z - (y - z) * indE z) = fun z => (y - z) * (ρ n z - indE z) :=
              funext fun z => by ring
            rw [heq] at h; rw [h]; ring
          rw [hsub, abs_mul, abs_of_nonneg (div_nonneg zero_le_two hμE_pos.le)]
          have hi_abs : IntervalIntegrable (fun z => |ρ n z - indE z|) volume (-R) R :=
            intervalIntegrable_on_sub (((hρ_cont n).continuousOn.integrableOn_Icc.sub hindE_int).abs)
              ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
          have h1 : |∫ z in (-R)..y, (y - z) * (ρ n z - indE z)| ≤ (2 * R) * ∫ z in (-R)..R, |ρ n z - indE z| := by
            calc |∫ z in (-R)..y, (y - z) * (ρ n z - indE z)|
                ≤ ∫ z in (-R)..y, |(y - z) * (ρ n z - indE z)| := intervalIntegral.abs_integral_le_integral_abs hy.1
              _ ≤ ∫ z in (-R)..y, (2 * R) * |ρ n z - indE z| := by
                  have hiL : IntervalIntegrable (fun z => |(y - z) * (ρ n z - indE z)|) volume (-R) y :=
                    intervalIntegrable_on_sub
                      ((((hρ_cont n).continuousOn.integrableOn_Icc.sub hindE_int).mono_set
                        (Set.Icc_subset_Icc_right hy.2)).continuousOn_mul
                        (continuous_const.sub continuous_id).continuousOn isCompact_Icc).abs ⟨le_rfl, hy.1⟩ ⟨hy.1, le_rfl⟩
                  have hiR : IntervalIntegrable (fun z => (2 * R) * |ρ n z - indE z|) volume (-R) y :=
                    (intervalIntegrable_on_sub (((hρ_cont n).continuousOn.integrableOn_Icc.sub hindE_int).abs)
                      ⟨le_rfl, hab.le⟩ hy).const_mul (2 * R)
                  refine intervalIntegral.integral_mono_on hy.1 hiL hiR fun z hz => ?_
                  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2)]
                  exact mul_le_mul_of_nonneg_right (by linarith [hy.2, hz.1]) (abs_nonneg _)
              _ = (2 * R) * ∫ z in (-R)..y, |ρ n z - indE z| := intervalIntegral.integral_const_mul _ _
              _ ≤ (2 * R) * ∫ z in (-R)..R, |ρ n z - indE z| := by
                  have hi_sub : IntegrableOn (fun z => |ρ n z - indE z|) (Set.Icc (-R) R) volume :=
                    ((hρ_cont n).continuousOn.integrableOn_Icc.sub hindE_int).abs
                  have hadd := intervalIntegral.integral_add_adjacent_intervals
                    (intervalIntegrable_on_sub hi_sub ⟨le_rfl, hab.le⟩ hy)
                    (intervalIntegrable_on_sub hi_sub hy ⟨hab.le, le_rfl⟩)
                  have hnn2 : 0 ≤ ∫ z in y..R, |ρ n z - indE z| := intervalIntegral.integral_nonneg hy.2 fun _ _ => abs_nonneg _
                  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          calc (2 / μE) * |∫ z in (-R)..y, (y - z) * (ρ n z - indE z)|
              ≤ (2 / μE) * ((2 * R) * ∫ z in (-R)..R, |ρ n z - indE z|) :=
                mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two hμE_pos.le)
            _ = (4 * R / μE) * ∫ z in (-R)..R, |ρ n z - indE z| := by ring
        obtain ⟨_, hD_fin, hD_int, hD_le⟩ :=
          integral_occ_abs_sub_le hB hB_meas hB_cont hab hxa hxb (hρ_cont n).measurable hindE_meas
            (hρ_cont n).continuousOn.integrableOn_Icc hindE_int
        let D_e : Ω → ℝ≥0∞ := fun ω =>
          ∫⁻ s in Set.Icc (0 : ℝ) ((exitTime B x (-R) R ω).toNNReal : ℝ),
            ENNReal.ofReal |ρ n (x + B s.toNNReal ω) - indE (x + B s.toNNReal ω)|
        have hRHS_pt : ∀ᵐ ω ∂P,
            (∫ s in (0 : ℝ)..(τm ω : ℝ), ρ n (x + B s.toNNReal ω)) ≤
              (t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m + (D_e ω).toReal := by
          filter_upwards [hclk_ae, htc_ae, hdy_bd, hD_fin, exitTime_lt_top_ae hB hB_meas hB_cont hxa hxb] with ω hclk htc hbd hDf hfin
          have hτm_le_exit : τm ω ≤ (exitTime B x (-R) R ω).toNNReal := by
            rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin.ne]; exact hτm_exit ω
          have hc_ρ : Continuous (fun s : ℝ => ρ n (x + B s.toNNReal ω)) :=
            (hρ_cont n).comp (continuous_const.add ((hB_cont ω).comp continuous_real_toNNReal))
          have hi_indE : IntegrableOn (fun s : ℝ => indE (x + B s.toNNReal ω)) (Set.Icc (0 : ℝ) (τm ω : ℝ)) volume :=
            Integrable.of_bound
              (hindE_meas.comp (measurable_const.add ((hB_cont ω).measurable.comp continuous_real_toNNReal.measurable))).aestronglyMeasurable
              1 (ae_of_all _ fun s => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hindE_nn _)]
                dsimp only [indE]; by_cases h : x + B s.toNNReal ω ∈ E
                · rw [Set.indicator_of_mem h]
                · rw [Set.indicator_of_notMem h]; exact zero_le_one)
          have hdiff_le : (∫ s in (0 : ℝ)..(τm ω : ℝ), ρ n (x + B s.toNNReal ω)) -
              (∫ s in (0 : ℝ)..(τm ω : ℝ), indE (x + B s.toNNReal ω)) ≤ (D_e ω).toReal := by
            rw [← intervalIntegral.integral_sub (hc_ρ.intervalIntegrable _ _)
              (intervalIntegrable_on_sub hi_indE ⟨le_rfl, NNReal.coe_nonneg _⟩ ⟨NNReal.coe_nonneg _, le_rfl⟩)]
            have h1 : (∫ s in (0 : ℝ)..(τm ω : ℝ), (ρ n (x + B s.toNNReal ω) - indE (x + B s.toNNReal ω))) ≤
                ∫ s in (0 : ℝ)..(τm ω : ℝ), |ρ n (x + B s.toNNReal ω) - indE (x + B s.toNNReal ω)| :=
              intervalIntegral.integral_mono_on (NNReal.coe_nonneg _)
                ((hc_ρ.intervalIntegrable _ _).sub (intervalIntegrable_on_sub hi_indE ⟨le_rfl, NNReal.coe_nonneg _⟩ ⟨NNReal.coe_nonneg _, le_rfl⟩))
                (intervalIntegrable_on_sub (hc_ρ.continuousOn.integrableOn_Icc.sub hi_indE).abs ⟨le_rfl, NNReal.coe_nonneg _⟩ ⟨NNReal.coe_nonneg _, le_rfl⟩)
                fun s _ => le_abs_self _
            have h2 : ENNReal.ofReal (∫ s in (0 : ℝ)..(τm ω : ℝ), |ρ n (x + B s.toNNReal ω) - indE (x + B s.toNNReal ω)|) ≤ D_e ω := by
              have hi_abs_ω : IntegrableOn (fun s : ℝ => |ρ n (x + B s.toNNReal ω) - indE (x + B s.toNNReal ω)|)
                  (Set.Icc (0 : ℝ) (τm ω : ℝ)) volume := (hc_ρ.continuousOn.integrableOn_Icc.sub hi_indE).abs
              rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_Icc_eq_integral_Ioc,
                ofReal_integral_eq_lintegral_ofReal hi_abs_ω (ae_of_all _ fun _ => abs_nonneg _)]
              exact lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hτm_le_exit)) le_rfl) le_rfl
            have h2' : (∫ s in (0 : ℝ)..(τm ω : ℝ), |ρ n (x + B s.toNNReal ω) - indE (x + B s.toNNReal ω)|) ≤ (D_e ω).toReal := by
              have := ENNReal.toReal_mono hDf.ne h2
              rwa [ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg (NNReal.coe_nonneg _) fun _ _ => abs_nonneg _)] at this
            linarith
          let u0 : ℝ≥0 := min (τm ω) (timeChange B σ x t ω)
          have hu0_le_τm : u0 ≤ τm ω := min_le_left _ _
          have hu0_le_tc : u0 ≤ timeChange B σ x t ω := min_le_right _ _
          have hsplit := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_on_sub hi_indE ⟨le_rfl, NNReal.coe_nonneg _⟩ ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hu0_le_τm⟩)
            (intervalIntegrable_on_sub hi_indE ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hu0_le_τm⟩ ⟨NNReal.coe_nonneg _, le_rfl⟩)
          have hpart1 : (∫ s in (0 : ℝ)..(u0 : ℝ), indE (x + B s.toNNReal ω)) ≤ (t : ℝ) / δ := by
            have hm_int_u0 : IntegrableOn (fun s : ℝ => (σ (x + B s.toNNReal ω) ^ 2)⁻¹) (Set.Icc (0 : ℝ) (u0 : ℝ)) volume := by
              refine ⟨(hm_meas.comp (measurable_const.add ((hB_cont ω).measurable.comp continuous_real_toNNReal.measurable))).aestronglyMeasurable, ?_⟩
              rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => hm_nn _)]
              exact hclk.1 u0
            have h1 : (∫ s in (0 : ℝ)..(u0 : ℝ), indE (x + B s.toNNReal ω)) ≤
                ∫ s in (0 : ℝ)..(u0 : ℝ), (1 / δ) * (σ (x + B s.toNNReal ω) ^ 2)⁻¹ := by
              refine intervalIntegral.integral_mono_on (NNReal.coe_nonneg _)
                (intervalIntegrable_on_sub hi_indE ⟨le_rfl, NNReal.coe_nonneg _⟩ ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hu0_le_τm⟩)
                ((intervalIntegrable_on_sub hm_int_u0 ⟨le_rfl, NNReal.coe_nonneg _⟩ ⟨NNReal.coe_nonneg _, le_rfl⟩).const_mul (1 / δ))
                fun s _ => ?_
              dsimp only [indE]
              by_cases hsE : x + B s.toNNReal ω ∈ E
              · rw [Set.indicator_of_mem hsE, one_div, inv_mul_eq_div, le_div_iff₀ hδ_pos, one_mul]
                exact hsE.2
              · rw [Set.indicator_of_notMem hsE]; exact mul_nonneg (by positivity) (hm_nn _)
            rw [intervalIntegral.integral_const_mul] at h1
            have hclk_u0_eq : (∫ s in (0 : ℝ)..(u0 : ℝ), (σ (x + B s.toNNReal ω) ^ 2)⁻¹) = (clock B σ x ω u0).toReal := by
              have hEq := ofReal_integral_eq_lintegral_ofReal hm_int_u0 (ae_of_all _ fun _ => hm_nn _)
              have hnn : 0 ≤ ∫ s in Set.Icc (0 : ℝ) (u0 : ℝ), (σ (x + B s.toNNReal ω) ^ 2)⁻¹ :=
                setIntegral_nonneg measurableSet_Icc fun _ _ => hm_nn _
              rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_Icc_eq_integral_Ioc]
              dsimp only [clock]; rw [← hEq, ENNReal.toReal_ofReal hnn]
            have hclk_le_t : (clock B σ x ω u0).toReal ≤ (t : ℝ) := by
              have hle : clock B σ x ω u0 ≤ clock B σ x ω (timeChange B σ x t ω) :=
                lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hu0_le_tc)) le_rfl) le_rfl
              rw [htc.2.1 t] at hle
              simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hle
            rw [hclk_u0_eq] at h1
            calc (∫ s in (0 : ℝ)..(u0 : ℝ), indE (x + B s.toNNReal ω))
                ≤ (1 / δ) * (clock B σ x ω u0).toReal := h1
              _ ≤ (1 / δ) * (t : ℝ) := mul_le_mul_of_nonneg_left hclk_le_t (by positivity)
              _ = (t : ℝ) / δ := by ring
          have hpart2 : (∫ s in (u0 : ℝ)..(τm ω : ℝ), indE (x + B s.toNNReal ω)) ≤ (M : ℝ) / (2 : ℝ) ^ m := by
            have h1 : (∫ s in (u0 : ℝ)..(τm ω : ℝ), indE (x + B s.toNNReal ω)) ≤
                ∫ _s in (u0 : ℝ)..(τm ω : ℝ), (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr hu0_le_τm)
                (intervalIntegrable_on_sub hi_indE ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hu0_le_τm⟩ ⟨NNReal.coe_nonneg _, le_rfl⟩)
                intervalIntegrable_const fun s _ => ?_
              dsimp only [indE]; by_cases h : x + B s.toNNReal ω ∈ E
              · rw [Set.indicator_of_mem h]
              · rw [Set.indicator_of_notMem h]; exact zero_le_one
            simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
            have hgap : (τm ω : ℝ) - (u0 : ℝ) ≤ (M : ℝ) / (2 : ℝ) ^ m := by
              rcases le_total (τm ω) (timeChange B σ x t ω) with hle | hge
              · have : u0 = τm ω := min_eq_left hle
                rw [this, sub_self]; positivity
              · have hu0_eq : u0 = timeChange B σ x t ω := min_eq_right hge
                have htc_le_M : timeChange B σ x t ω ≤ M := le_trans hge (hτm_M ω)
                have hmin_eq : min M (timeChange B σ x t ω) = timeChange B σ x t ω := min_eq_right htc_le_M
                have h2 := (hbd t M m).2
                rw [← NNReal.coe_min, hmin_eq] at h2
                have hτ_le_dy : (τm ω : ℝ) ≤ (dyadicTimeStop B σ x t M m ω : ℝ) := NNReal.coe_le_coe.mpr (min_le_left _ _)
                rw [hu0_eq]; linarith
            exact le_trans h1 hgap
          linarith
        have hφ_cont : ContinuousOn φ (Set.Icc (-R) R) := by
          have hker : Set.EqOn φ
              (fun y => -y + (2 / μE) * (y * (∫ z in (-R)..y, indE z) - ∫ z in (-R)..y, z * indE z))
              (Set.Icc (-R) R) := by
            intro y hy
            dsimp only [φ]
            have hi1 : IntervalIntegrable (fun z => y * indE z) volume (-R) y :=
              (intervalIntegrable_on_sub hindE_int ⟨le_rfl, hab.le⟩ hy).const_mul y
            have hi2 : IntervalIntegrable (fun z => z * indE z) volume (-R) y :=
              intervalIntegrable_on_sub (hindE_int.continuousOn_mul continuousOn_id isCompact_Icc) ⟨le_rfl, hab.le⟩ hy
            have hsub := intervalIntegral.integral_sub hi1 hi2
            have hrew : (fun z => y * indE z - z * indE z) = fun z => (y - z) * indE z := funext fun z => by ring
            rw [hrew, intervalIntegral.integral_const_mul] at hsub
            rw [hsub]
          have hc1 : ContinuousOn (fun y => ∫ z in (-R)..y, indE z) (Set.Icc (-R) R) :=
            continuousOn_primitive_Icc hab.le hindE_int
          have hc2 : ContinuousOn (fun y => ∫ z in (-R)..y, z * indE z) (Set.Icc (-R) R) :=
            continuousOn_primitive_Icc hab.le (hindE_int.continuousOn_mul continuousOn_id isCompact_Icc)
          exact (continuousOn_id.neg.add (continuousOn_const.mul ((continuousOn_id.mul hc1).sub hc2))).congr hker
        let φ_ext : ℝ → ℝ := fun y => φ (max (-R) (min R y))
        have hφ_ext_cont : Continuous φ_ext :=
          hφ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
            fun y => ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
        have hφ_int : Integrable (fun ω => φ (x + B (τm ω) ω)) P := by
          have hae : (fun ω => φ_ext (x + B (τm ω) ω)) =ᵐ[P] fun ω => φ (x + B (τm ω) ω) := by
            filter_upwards [hB0_ae] with ω hω0
            have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
            have hIcc := exitTime_Icc_of_le hB_cont h0 (hτm_exit ω)
            dsimp only [φ_ext]; rw [min_eq_right hIcc.2, max_eq_right hIcc.1]
          refine (Integrable.of_bound (hφ_ext_cont.measurable.comp hXτm_meas).aestronglyMeasurable
            (3 * R + 2) (ae_of_all _ fun ω => ?_)).congr hae
          have hmem : max (-R) (min R (x + B (τm ω) ω)) ∈ Set.Icc (-R) R :=
            ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
          have hb := hφ_bounds _ hmem
          have hya : |max (-R) (min R (x + B (τm ω) ω))| ≤ R := abs_le.mpr hmem
          dsimp only [φ_ext, Function.comp_apply]; rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [abs_nonneg (max (-R) (min R (x + B (τm ω) ω)))], by linarith⟩
        have hφn_cont : Continuous φn := continuous_iff_continuousAt.mpr fun y => (hφn_deriv y).continuousAt
        have hφn_int : Integrable (fun ω => φn (x + B (τm ω) ω)) P := by
          obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hφn_cont.continuousOn
          refine Integrable.of_bound (hφn_cont.measurable.comp hXτm_meas).aestronglyMeasurable (max C0 0) ?_
          filter_upwards [hB0_ae] with ω hω0
          have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
          exact le_trans (hC0 _ (exitTime_Icc_of_le hB_cont h0 (hτm_exit ω))) (le_max_left _ _)
        have hρ_int : Integrable (fun ω => ∫ s in (0 : ℝ)..(τm ω : ℝ), ρ n (x + B s.toNNReal ω)) P := by
          let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (0 : ℝ) (τm p.2 : ℝ)}
          have hS_m : MeasurableSet S :=
            (measurableSet_lt measurable_const measurable_fst).inter
              (measurableSet_le measurable_fst (NNReal.continuous_coe.measurable.comp (hτm_meas.comp measurable_snd)))
          have hm_ρ : Measurable (fun ω => ∫ s in (0 : ℝ)..(τm ω : ℝ), ρ n (x + B s.toNNReal ω)) := by
            have hrew : (fun ω => ∫ s in (0 : ℝ)..(τm ω : ℝ), ρ n (x + B s.toNNReal ω)) =
                fun ω => ∫ s, Set.indicator S (fun p => ρ n (x + B p.1.toNNReal p.2)) (s, ω) ∂volume := by
              funext ω
              rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg _), ← integral_indicator measurableSet_Ioc]
              refine integral_congr_ae (ae_of_all _ fun s => ?_); dsimp only
              by_cases hs : s ∈ Set.Ioc (0 : ℝ) (τm ω : ℝ)
              · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (s, ω) ∈ S from hs)]
              · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (s, ω) ∉ S from hs)]
            rw [hrew]
            exact (((hρ_cont n).measurable.comp (measurable_const.add (measurable_B_uncurry hB_meas hB_cont))).indicator
              hS_m).stronglyMeasurable.integral_prod_left'.measurable
          obtain ⟨Mρ, hMρ⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn (hρ_cont n).continuousOn
          refine Integrable.of_bound hm_ρ.aestronglyMeasurable ((M : ℝ) * max Mρ 0) ?_
          filter_upwards [hB0_ae] with ω hω0
          have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (τm ω : ℝ))
            (C := max Mρ 0) (f := fun s => ρ n (x + B s.toNNReal ω)) (fun s hs => by
              rw [Set.uIoc_of_le (NNReal.coe_nonneg _)] at hs
              have hs_le : s.toNNReal ≤ τm ω := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]; exact hs.2
              exact le_trans (hMρ _ (exitTime_Icc_of_le hB_cont h0 (le_trans (ENNReal.coe_le_coe.mpr hs_le) (hτm_exit ω)))) (le_max_left _ _))
          rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h1
          have hle_M : (τm ω : ℝ) ≤ (M : ℝ) := NNReal.coe_le_coe.mpr (hτm_M ω)
          calc ‖∫ s in (0 : ℝ)..(τm ω : ℝ), ρ n (x + B s.toNNReal ω)‖
              ≤ max Mρ 0 * (τm ω : ℝ) := h1
            _ ≤ max Mρ 0 * (M : ℝ) := mul_le_mul_of_nonneg_left hle_M (le_max_right _ _)
            _ = (M : ℝ) * max Mρ 0 := mul_comm _ _
        have hdyn' : (∫ ω, φn (x + B (τm ω) ω) ∂P) - φn x =
            (1 / μE) * ∫ ω, (∫ s in (0 : ℝ)..(τm ω : ℝ), ρ n (x + B s.toNNReal ω)) ∂P := by
          have hrew : (∫ ω, (∫ s in (0 : ℝ)..(τm ω : ℝ), φn'' (x + B s.toNNReal ω)) ∂P) =
              (2 / μE) * ∫ ω, (∫ s in (0 : ℝ)..(τm ω : ℝ), ρ n (x + B s.toNNReal ω)) ∂P := by
            dsimp only [φn'']
            simp_rw [intervalIntegral.integral_const_mul, integral_const_mul]
          rw [hrew] at hdyn
          rw [hdyn]; ring
        have hL_le : (∫ ω, φ (x + B (τm ω) ω) ∂P) ≤
            (∫ ω, φn (x + B (τm ω) ω) ∂P) + (4 * R / μE) * ∫ z in (-R)..R, |ρ n z - indE z| := by
          have hpt_le : ∀ᵐ ω ∂P, φ (x + B (τm ω) ω) ≤
              φn (x + B (τm ω) ω) + (4 * R / μE) * ∫ z in (-R)..R, |ρ n z - indE z| := by
            filter_upwards [hB0_ae] with ω hω0
            have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
            have hd := hφ_dist _ (exitTime_Icc_of_le hB_cont h0 (hτm_exit ω))
            linarith [(abs_le.mp hd).1]
          have h1 := integral_mono_ae hφ_int (hφn_int.add (integrable_const ((4 * R / μE) * ∫ z in (-R)..R, |ρ n z - indE z|))) hpt_le
          have hadd_eq : (∫ ω, (φn (x + B (τm ω) ω) + (4 * R / μE) * ∫ z in (-R)..R, |ρ n z - indE z|) ∂P) =
              (∫ ω, φn (x + B (τm ω) ω) ∂P) + (4 * R / μE) * ∫ z in (-R)..R, |ρ n z - indE z| := by
            rw [integral_add hφn_int (integrable_const _), integral_const]; simp
          exact le_trans h1 hadd_eq.le
        have hx_le : φn x - φ x ≤ (4 * R / μE) * ∫ z in (-R)..R, |ρ n z - indE z| :=
          le_trans (le_abs_self _) (hφ_dist x ⟨hxa, hxb⟩)
        have hRHS_int_le : (∫ ω, (∫ s in (0 : ℝ)..(τm ω : ℝ), ρ n (x + B s.toNNReal ω)) ∂P) ≤
            (t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m + 4 * R * ∫ z in (-R)..R, |ρ n z - indE z| := by
          have h1 := integral_mono_ae hρ_int ((integrable_const ((t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m)).add hD_int) hRHS_pt
          have hadd_eq : (∫ ω, ((t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m + (D_e ω).toReal) ∂P) =
              (t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m + ∫ ω, (D_e ω).toReal ∂P := by
            rw [integral_add (integrable_const _) hD_int, integral_const]; simp; rfl
          have hD_le' : (∫ ω, (D_e ω).toReal ∂P) ≤ 4 * R * ∫ z in (-R)..R, |ρ n z - indE z| := by
            have : 2 * (R - (-R)) = 4 * R := by ring
            rwa [this] at hD_le
          linarith [le_trans h1 hadd_eq.le]
        have hRHS_scaled := mul_le_mul_of_nonneg_left hRHS_int_le (div_nonneg zero_le_one hμE_pos.le)
        have heq_alg : (1 / μE) * ((t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m + 4 * R * ∫ z in (-R)..R, |ρ n z - indE z|) =
            (1 / μE) * ((t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m) + (4 * R / μE) * ∫ z in (-R)..R, |ρ n z - indE z| := by ring
        linarith
      have hlim_n : Tendsto (fun n : ℕ =>
          (1 / μE) * ((t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m) +
            ((4 * R / μE) + (4 * R / μE) + (4 * R / μE)) * ∫ z in (-R)..R, |ρ n z - indE z|) atTop
          (𝓝 ((1 / μE) * ((t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m))) := by
        simpa using tendsto_const_nhds.add (hρ_tend.const_mul ((4 * R / μE) + (4 * R / μE) + (4 * R / μE)))
      have hφ_final : (∫ ω, φ (x + B (τm ω) ω) ∂P) - φ x ≤ (1 / μE) * ((t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m) :=
        ge_of_tendsto hlim_n (Filter.Eventually.of_forall hstep_n)
      have habs_int : Integrable (fun ω => |x + B (τm ω) ω|) P := by
        refine Integrable.of_bound hXτm_meas.abs.aestronglyMeasurable R ?_
        filter_upwards [hB0_ae] with ω hω0
        have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_le.mpr (exitTime_Icc_of_le hB_cont h0 (hτm_exit ω))
      have hφ_int_ge : (∫ ω, |x + B (τm ω) ω| ∂P) - 2 ≤ ∫ ω, φ (x + B (τm ω) ω) ∂P := by
        have hφ_cont2 : ContinuousOn φ (Set.Icc (-R) R) := by
          have hker : Set.EqOn φ
              (fun y => -y + (2 / μE) * (y * (∫ z in (-R)..y, indE z) - ∫ z in (-R)..y, z * indE z))
              (Set.Icc (-R) R) := by
            intro y hy; dsimp only [φ]
            have hi1 : IntervalIntegrable (fun z => y * indE z) volume (-R) y :=
              (intervalIntegrable_on_sub hindE_int ⟨le_rfl, hab.le⟩ hy).const_mul y
            have hi2 : IntervalIntegrable (fun z => z * indE z) volume (-R) y :=
              intervalIntegrable_on_sub (hindE_int.continuousOn_mul continuousOn_id isCompact_Icc) ⟨le_rfl, hab.le⟩ hy
            have hsub := intervalIntegral.integral_sub hi1 hi2
            have hrew : (fun z => y * indE z - z * indE z) = fun z => (y - z) * indE z := funext fun z => by ring
            rw [hrew, intervalIntegral.integral_const_mul] at hsub; rw [hsub]
          exact (continuousOn_id.neg.add (continuousOn_const.mul
            ((continuousOn_id.mul (continuousOn_primitive_Icc hab.le hindE_int)).sub
              (continuousOn_primitive_Icc hab.le (hindE_int.continuousOn_mul continuousOn_id isCompact_Icc))))).congr hker
        let φ_ext : ℝ → ℝ := fun y => φ (max (-R) (min R y))
        have hφ_ext_cont : Continuous φ_ext :=
          hφ_cont2.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
            fun y => ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
        have hφ_int : Integrable (fun ω => φ (x + B (τm ω) ω)) P := by
          have hae : (fun ω => φ_ext (x + B (τm ω) ω)) =ᵐ[P] fun ω => φ (x + B (τm ω) ω) := by
            filter_upwards [hB0_ae] with ω hω0
            have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
            have hIcc := exitTime_Icc_of_le hB_cont h0 (hτm_exit ω)
            dsimp only [φ_ext]; rw [min_eq_right hIcc.2, max_eq_right hIcc.1]
          refine (Integrable.of_bound (hφ_ext_cont.measurable.comp hXτm_meas).aestronglyMeasurable
            (3 * R + 2) (ae_of_all _ fun ω => ?_)).congr hae
          have hmem : max (-R) (min R (x + B (τm ω) ω)) ∈ Set.Icc (-R) R :=
            ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
          have hb := hφ_bounds _ hmem
          have hya : |max (-R) (min R (x + B (τm ω) ω))| ≤ R := abs_le.mpr hmem
          dsimp only [φ_ext, Function.comp_apply]; rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [abs_nonneg (max (-R) (min R (x + B (τm ω) ω)))], by linarith⟩
        have h1 := integral_mono_ae (habs_int.sub (integrable_const (2 : ℝ))) hφ_int (by
          filter_upwards [hB0_ae] with ω hω0
          have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
          exact (hφ_bounds _ (exitTime_Icc_of_le hB_cont h0 (hτm_exit ω))).1)
        have hsub_eq : (∫ ω, (|x + B (τm ω) ω| - 2) ∂P) = (∫ ω, |x + B (τm ω) ω| ∂P) - 2 := by
          rw [integral_sub habs_int (integrable_const (2 : ℝ)), integral_const]; simp
        exact le_trans hsub_eq.ge h1
      have hφx_ub : φ x ≤ 3 * |x| + 2 := (hφ_bounds x ⟨hxa, hxb⟩).2
      have hmul_eq : (1 / μE) * ((t : ℝ) / δ + (M : ℝ) / (2 : ℝ) ^ m) =
          (1 / (μE * δ)) * (t : ℝ) + (1 / μE) * ((M : ℝ) / (2 : ℝ) ^ m) := by ring
      linarith
    have hbound_M : ∀ M : ℝ≥0,
        (∫ ω, |x + B (min (min M (timeChange B σ x t ω)) (stoppedExit B x (-R) R M ω)) ω| ∂P) ≤
          3 * |x| + 4 + (1 / (μE * δ)) * (t : ℝ) := by
      intro M
      have hlimL : Tendsto (fun m : ℕ =>
          ∫ ω, |x + B (min (dyadicTimeStop B σ x t M m ω) (stoppedExit B x (-R) R M ω)) ω| ∂P) atTop
          (𝓝 (∫ ω, |x + B (min (min M (timeChange B σ x t ω)) (stoppedExit B x (-R) R M ω)) ω| ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ => R) ?_ (integrable_const R) ?_ ?_
        · intro m
          have hmτ : Measurable (fun ω => min (dyadicTimeStop B σ x t M m ω) (stoppedExit B x (-R) R M ω)) :=
            (measurable_dyadicTimeStop hB_meas hB_cont hσ_meas x t M m).min
              (measurable_stoppedExit hB_meas hB_cont x (-R) R M)
          have hX : Measurable (fun ω => x + B (min (dyadicTimeStop B σ x t M m ω) (stoppedExit B x (-R) R M ω)) ω) := by
            simpa [Function.comp_def, ← NNReal.coe_min, Real.toNNReal_coe] using
              ((measurable_B_uncurry hB_meas hB_cont).comp
                ((NNReal.continuous_coe.measurable.comp hmτ).prodMk measurable_id)).const_add x
          exact hX.abs.aestronglyMeasurable
        · intro m
          filter_upwards [hB0_ae] with ω hω0
          have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
          have hle : ((min (dyadicTimeStop B σ x t M m ω) (stoppedExit B x (-R) R M ω) : ℝ≥0) : ℝ≥0∞) ≤
              exitTime B x (-R) R ω :=
            le_trans (ENNReal.coe_le_coe.mpr (min_le_right _ _)) (by rw [coe_stoppedExit]; exact min_le_right _ _)
          rw [Real.norm_eq_abs, abs_abs]
          exact abs_le.mpr (exitTime_Icc_of_le hB_cont h0 hle)
        · filter_upwards [hdy_tend] with ω hdt
          have hmin_t : Tendsto (fun m : ℕ => min (dyadicTimeStop B σ x t M m ω) (stoppedExit B x (-R) R M ω)) atTop
              (𝓝 (min (min M (timeChange B σ x t ω)) (stoppedExit B x (-R) R M ω))) :=
            (hdt t M).min tendsto_const_nhds
          exact (((continuous_const.add (hB_cont ω)).abs).tendsto _).comp hmin_t
      have hlimR : Tendsto (fun m : ℕ =>
          3 * |x| + 4 + (1 / (μE * δ)) * (t : ℝ) + (1 / μE) * ((M : ℝ) / (2 : ℝ) ^ m)) atTop
          (𝓝 (3 * |x| + 4 + (1 / (μE * δ)) * (t : ℝ))) := by
        have h0 : Tendsto (fun m : ℕ => (M : ℝ) * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul (M : ℝ)
        have h0' : Tendsto (fun m : ℕ => (1 / μE) * ((M : ℝ) / (2 : ℝ) ^ m)) atTop (𝓝 0) := by
          have h := h0.const_mul (1 / μE)
          simp only [mul_zero] at h
          exact h.congr fun m => by simp [inv_pow, div_eq_mul_inv]
        simpa using tendsto_const_nhds.add h0'
      exact le_of_tendsto_of_tendsto hlimL hlimR (Filter.Eventually.of_forall (hbound_Mm M))
    have hlim_k : Tendsto (fun k : ℕ =>
        ∫ ω, |x + B (min (min (k : ℝ≥0) (timeChange B σ x t ω)) (stoppedExit B x (-R) R (k : ℝ≥0) ω)) ω| ∂P) atTop
        (𝓝 (∫ ω, |x + B (min (timeChange B σ x t ω) (exitTime B x (-R) R ω).toNNReal) ω| ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => R) ?_ (integrable_const R) ?_ ?_
      · intro k
        have htc_m := aemeasurable_timeChange hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x t
        have hmin_m : AEMeasurable (fun ω => min (min (k : ℝ≥0) (timeChange B σ x t ω)) (stoppedExit B x (-R) R (k : ℝ≥0) ω)) P :=
          (aemeasurable_const.min htc_m).min (measurable_stoppedExit hB_meas hB_cont x (-R) R k).aemeasurable
        have hX : AEMeasurable (fun ω => x + B (min (min (k : ℝ≥0) (timeChange B σ x t ω)) (stoppedExit B x (-R) R (k : ℝ≥0) ω)) ω) P := by
          have h1 := (measurable_B_uncurry hB_meas hB_cont).comp_aemeasurable
            ((NNReal.continuous_coe.measurable.comp_aemeasurable hmin_m).prodMk aemeasurable_id)
          simpa [Function.comp_def, ← NNReal.coe_min, Real.toNNReal_coe] using h1.const_add x
        exact hX.abs.aestronglyMeasurable
      · intro k
        filter_upwards [hB0_ae] with ω hω0
        have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
        have hle : ((min (min (k : ℝ≥0) (timeChange B σ x t ω)) (stoppedExit B x (-R) R (k : ℝ≥0) ω) : ℝ≥0) : ℝ≥0∞) ≤
            exitTime B x (-R) R ω :=
          le_trans (ENNReal.coe_le_coe.mpr (min_le_right _ _)) (by rw [coe_stoppedExit]; exact min_le_right _ _)
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_le.mpr (exitTime_Icc_of_le hB_cont h0 hle)
      · filter_upwards [exitTime_lt_top_ae hB hB_meas hB_cont hxa hxb] with ω hfin
        let k0 : ℕ := max (Nat.ceil (timeChange B σ x t ω : ℝ)) (Nat.ceil ((exitTime B x (-R) R ω).toNNReal : ℝ))
        refine tendsto_atTop_of_eventually_const (i₀ := k0) fun k hk => ?_
        have htc_le : timeChange B σ x t ω ≤ (k : ℝ≥0) := by
          rw [← NNReal.coe_le_coe]
          exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_left _ _) hk))
        have hex_le : (exitTime B x (-R) R ω).toNNReal ≤ (k : ℝ≥0) := by
          rw [← NNReal.coe_le_coe]
          exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
        have hstop_eq : stoppedExit B x (-R) R (k : ℝ≥0) ω = (exitTime B x (-R) R ω).toNNReal := by
          apply ENNReal.coe_injective
          rw [coe_stoppedExit, ENNReal.coe_toNNReal hfin.ne, min_eq_right]
          calc exitTime B x (-R) R ω = ((exitTime B x (-R) R ω).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin.ne).symm
            _ ≤ ((k : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hex_le
        rw [min_eq_right htc_le, hstop_eq]
    exact le_of_tendsto hlim_k (Filter.Eventually.of_forall fun k => hbound_M (k : ℝ≥0))
  let Rseq : ℕ → ℝ := fun k => max |x| 1 + 1 + (k : ℝ)
  have hRseq_gt : ∀ k, max |x| 1 < Rseq k := fun k => by dsimp only [Rseq]; linarith
  have htc_aem := aemeasurable_timeChange hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x t
  let tcM : Ω → ℝ≥0 := htc_aem.mk (timeChange B σ x t)
  have htcM_meas : Measurable tcM := htc_aem.measurable_mk
  have htcM_ae : timeChange B σ x t =ᵐ[P] tcM := htc_aem.ae_eq_mk
  let gseq : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal |x + B (min (tcM ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) ω|
  have hgseq_meas : ∀ k, Measurable (gseq k) := fun k => by
    have hmin_m : Measurable (fun ω => min (tcM ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) :=
      htcM_meas.min (ENNReal.measurable_toNNReal.comp (measurable_exitTime hB_meas hB_cont x (-Rseq k) (Rseq k)))
    have hX : Measurable (fun ω => x + B (min (tcM ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) ω) := by
      simpa [Function.comp_def, ← NNReal.coe_min, Real.toNNReal_coe] using
        ((measurable_B_uncurry hB_meas hB_cont).comp
          ((NNReal.continuous_coe.measurable.comp hmin_m).prodMk measurable_id)).const_add x
    exact ENNReal.measurable_ofReal.comp hX.abs
  have hgseq_lint_le : ∀ k, (∫⁻ ω, gseq k ω ∂P) ≤ ENNReal.ofReal (3 * |x| + 4 + (1 / (μE * δ)) * (t : ℝ)) := by
    intro k
    have hR := hRseq_gt k
    have hxa : -Rseq k ≤ x := by linarith [neg_abs_le x, le_max_left |x| 1]
    have hxb : x ≤ Rseq k := by linarith [le_abs_self x, le_max_left |x| 1]
    have hae_eq : (fun ω => |x + B (min (tcM ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) ω|) =ᵐ[P]
        fun ω => |x + B (min (timeChange B σ x t ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) ω| :=
      htcM_ae.mono fun ω hω => by simp [hω]
    have hint_k : Integrable (fun ω => |x + B (min (timeChange B σ x t ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) ω|) P := by
      have hm_k : Measurable (fun ω => |x + B (min (tcM ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) ω|) := by
        have hmin_m : Measurable (fun ω => min (tcM ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) :=
          htcM_meas.min (ENNReal.measurable_toNNReal.comp (measurable_exitTime hB_meas hB_cont x (-Rseq k) (Rseq k)))
        have hX : Measurable (fun ω => x + B (min (tcM ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) ω) := by
          simpa [Function.comp_def, ← NNReal.coe_min, Real.toNNReal_coe] using
            ((measurable_B_uncurry hB_meas hB_cont).comp
              ((NNReal.continuous_coe.measurable.comp hmin_m).prodMk measurable_id)).const_add x
        exact hX.abs
      refine (Integrable.of_bound hm_k.aestronglyMeasurable (Rseq k) ?_).congr hae_eq
      filter_upwards [hB0_ae, exitTime_lt_top_ae hB hB_meas hB_cont hxa hxb] with ω hω0 hfin
      have h0 : -Rseq k ≤ x + B 0 ω ∧ x + B 0 ω ≤ Rseq k := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
      have hle : ((min (tcM ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal : ℝ≥0) : ℝ≥0∞) ≤
          exitTime B x (-Rseq k) (Rseq k) ω :=
        le_trans (ENNReal.coe_le_coe.mpr (min_le_right _ _)) (by rw [ENNReal.coe_toNNReal hfin.ne])
      rw [Real.norm_eq_abs, abs_abs]
      exact abs_le.mpr (exitTime_Icc_of_le hB_cont h0 hle)
    have hl_eq : (∫⁻ ω, gseq k ω ∂P) =
        ENNReal.ofReal (∫ ω, |x + B (min (timeChange B σ x t ω) (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal) ω| ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_k (ae_of_all _ fun _ => abs_nonneg _)]
      exact lintegral_congr_ae (hae_eq.mono fun ω hω => by dsimp only [gseq]; dsimp only at hω; rw [hω])
    rw [hl_eq]
    exact ENNReal.ofReal_le_ofReal (hbound_R (Rseq k) hR)
  have hfin_all : ∀ᵐ ω ∂P, ∀ k : ℕ, exitTime B x (-Rseq k) (Rseq k) ω < ∞ := by
    rw [ae_all_iff]; intro k
    have hR := hRseq_gt k
    exact exitTime_lt_top_ae hB hB_meas hB_cont (by linarith [neg_abs_le x, le_max_left |x| 1])
      (by linarith [le_abs_self x, le_max_left |x| 1])
  have hliminf_eq : ∀ᵐ ω ∂P,
      ENNReal.ofReal |diffusion B σ x t ω| = Filter.liminf (fun k => gseq k ω) atTop := by
    filter_upwards [htcM_ae, hfin_all] with ω hω_tc hfin_k
    obtain ⟨Mb, hMb⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := timeChange B σ x t ω)).exists_bound_of_continuousOn
      (hB_cont ω).continuousOn
    let k0 : ℕ := Nat.ceil (max Mb 0) + 1
    have hev : ∀ᶠ k : ℕ in atTop, gseq k ω = ENNReal.ofReal |diffusion B σ x t ω| := by
      refine Filter.eventually_atTop.mpr ⟨k0, fun k hk => ?_⟩
      have htc_le_ex : (timeChange B σ x t ω : ℝ≥0∞) ≤ exitTime B x (-Rseq k) (Rseq k) ω := by
        refine le_sInf ?_
        rintro _ ⟨r, rfl, hr⟩
        by_contra hlt; push Not at hlt
        have hle_r : r ≤ timeChange B σ x t ω := (ENNReal.coe_lt_coe.mp hlt).le
        have hBr : |B r ω| ≤ Mb := by simpa [Real.norm_eq_abs] using hMb r ⟨bot_le, hle_r⟩
        have hRk_big : |x| + Mb < Rseq k := by
          have h1 : Mb ≤ (k0 : ℝ) - 1 := by
            have : Mb ≤ (Nat.ceil (max Mb 0) : ℝ) := le_trans (le_max_left Mb 0) (Nat.le_ceil _)
            dsimp only [k0]; push_cast; linarith
          have h2 : (k0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          dsimp only [Rseq]; linarith [le_max_left |x| 1]
        rcases hr with ha | hb
        · linarith [neg_abs_le x, neg_abs_le (B r ω)]
        · linarith [le_abs_self x, le_abs_self (B r ω)]
      have htc_le_nn : timeChange B σ x t ω ≤ (exitTime B x (-Rseq k) (Rseq k) ω).toNNReal := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hfin_k k).ne]; exact htc_le_ex
      dsimp only [gseq]
      rw [← hω_tc, min_eq_left htc_le_nn]; rfl
    exact (Tendsto.liminf_eq (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))).symm
  have hlint_diff_le : (∫⁻ ω, ENNReal.ofReal |diffusion B σ x t ω| ∂P) ≤
      ENNReal.ofReal (3 * |x| + 4 + (1 / (μE * δ)) * (t : ℝ)) := by
    calc (∫⁻ ω, ENNReal.ofReal |diffusion B σ x t ω| ∂P)
        = ∫⁻ ω, Filter.liminf (fun k => gseq k ω) atTop ∂P := lintegral_congr_ae hliminf_eq
      _ ≤ Filter.liminf (fun k => ∫⁻ ω, gseq k ω ∂P) atTop := lintegral_liminf_le hgseq_meas
      _ ≤ ENNReal.ofReal (3 * |x| + 4 + (1 / (μE * δ)) * (t : ℝ)) :=
          Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hgseq_lint_le).frequently
  have hdiff_int : Integrable (diffusion B σ x t) P := by
    refine ⟨aestronglyMeasurable_diffusion hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x t, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.enorm_eq_ofReal_abs]
    exact lt_of_le_of_lt hlint_diff_le ENNReal.ofReal_lt_top
  refine ⟨hdiff_int, ?_⟩
  have hEq := ofReal_integral_eq_lintegral_ofReal hdiff_int.abs (ae_of_all _ fun _ => abs_nonneg _)
  have hnn : 0 ≤ 3 * |x| + 4 + (1 / (μE * δ)) * (t : ℝ) := by positivity
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp (hEq.symm ▸ hlint_diff_le)
end
end M6
namespace M7
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
open OMA.S_mo_228950
open M1
open M2
open M3
open M4
open M5
open M6
noncomputable section
private lemma measurable_dyadicTimeStop_browFilt_aux {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) (hσ_meas : Measurable σ)
    (x : ℝ) (r u : ℝ≥0) (m : ℕ) (hsub : browFilt B u ≤ ‹MeasurableSpace Ω›) :
    Measurable (dyadicTimeStop B σ x r u m) := by
  refine measurable_of_Iic fun v => ?_
  change MeasurableSet {ω | dyadicTimeStop B σ x r u m ω ≤ v}
  by_cases huv : u ≤ v
  · have : {ω | dyadicTimeStop B σ x r u m ω ≤ v} = Set.univ :=
      Set.eq_univ_of_forall fun ω => le_trans (dyadicTimeStop_le_M B σ x r u m ω) huv
    rw [this]; exact MeasurableSet.univ
  · exact hsub _ (browFilt_mono (le_of_lt (lt_of_not_ge huv)) _
      (measurableSet_dyadicTimeStop_le hB_cont hσ_meas x r u m v))
private lemma measurable_B_at_browFilt_stop_aux {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (x : ℝ) (u : ℝ≥0) (hsub : browFilt B u ≤ ‹MeasurableSpace Ω›)
    {τ : Ω → ℝ≥0} (hτ_meas : Measurable τ) :
    Measurable (fun ω => x + B (min (τ ω) u) ω) := by
  have h1 := measurable_B_uncurry_on_Icc hB_cont u
  have h2 : Measurable (fun p : ℝ × Ω => B (min p.1.toNNReal u) p.2) :=
    h1.mono (sup_le_sup_left (MeasurableSpace.comap_mono hsub) _) le_rfl
  simpa [Function.comp_def, Real.toNNReal_coe] using
    (h2.comp ((NNReal.continuous_coe.measurable.comp hτ_meas).prodMk measurable_id)).const_add x
private lemma measurable_iInf_aux {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ≥0}
    (hf : ∀ m, Measurable (f m)) : Measurable (fun ω => ⨅ m, f m ω) :=
  Measurable.iInf hf
lemma history_inter_le_browFilt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ r, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) (s u : ℝ≥0) {E : Set Ω}
    (hE : @MeasurableSet Ω (history (diffusion B σ x) s) E) :
    ∃ A : Set Ω, @MeasurableSet Ω (browFilt B u) A ∧
      (E ∩ {ω | (s : ℝ≥0∞) ≤ clock B σ x ω u} : Set Ω) =ᵐ[P] A := by
  have htc := timeChange_properties_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hbd := dyadicTimeStop_bounds_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have htend := dyadicTimeStop_tendsto_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  let F : Set Ω := {ω | (s : ℝ≥0∞) ≤ clock B σ x ω u}
  have hF_filt : @MeasurableSet Ω (browFilt B u) F :=
    (measurable_browFilt_clock hB_cont hσ_meas x u) measurableSet_Ici
  let 𝒢 : MeasurableSpace Ω :=
    { MeasurableSet' := fun D => ∃ A : Set Ω, @MeasurableSet Ω (browFilt B u) A ∧ (D ∩ F : Set Ω) =ᵐ[P] A
      measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω (browFilt B u), by simp⟩
      measurableSet_compl := fun D ⟨A, hA_m, hA_ae⟩ => by
        refine ⟨F \ A, hF_filt.diff hA_m, ?_⟩
        refine hA_ae.mono fun ω (hω : (ω ∈ D ∩ F) = (ω ∈ A)) => ?_
        change (ω ∈ Dᶜ ∩ F) = (ω ∈ F \ A)
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, ← hω]
        exact propext ⟨fun ⟨hD, hF⟩ => ⟨hF, fun h => hD h.1⟩, fun ⟨hF, hnot⟩ => ⟨fun hD => hnot ⟨hD, hF⟩, hF⟩⟩
      measurableSet_iUnion := fun f hf => by
        choose A hA_m hA_ae using hf
        refine ⟨⋃ n, A n, MeasurableSet.iUnion hA_m, ?_⟩
        have hall : ∀ᵐ ω ∂P, ∀ n, (ω ∈ f n ∩ F) = (ω ∈ A n) := ae_all_iff.mpr hA_ae
        refine hall.mono fun ω hω => ?_
        change (ω ∈ (⋃ n, f n) ∩ F) = (ω ∈ ⋃ n, A n)
        simp only [Set.mem_inter_iff, Set.mem_iUnion]
        exact propext ⟨fun ⟨⟨n, hfn⟩, hF⟩ => ⟨n, (hω n).mp ⟨hfn, hF⟩⟩,
          fun ⟨n, hAn⟩ => let ⟨hfn, hF⟩ := (hω n).mpr hAn; ⟨⟨n, hfn⟩, hF⟩⟩ }
  suffices hle : history (diffusion B σ x) s ≤ 𝒢 from hle E hE
  refine iSup_le fun ⟨r, hrs⟩ => ?_
  rintro D ⟨S, hS_meas, rfl⟩
  let T_lim : Ω → ℝ≥0 := fun ω => ⨅ m : ℕ, dyadicTimeStop B σ x r u m ω
  have hT_meas : @Measurable Ω ℝ≥0 (browFilt B u) _ T_lim :=
    @measurable_iInf_aux Ω (browFilt B u) (fun m ω => dyadicTimeStop B σ x r u m ω)
      (fun m => @measurable_dyadicTimeStop_browFilt_aux Ω (browFilt B u) B σ hB_cont hσ_meas x r u m le_rfl)
  let Y_u : Ω → ℝ := fun ω => x + B (min (T_lim ω) u) ω
  have hY_meas : @Measurable Ω ℝ (browFilt B u) _ Y_u :=
    @measurable_B_at_browFilt_stop_aux Ω (browFilt B u) B hB_cont x u le_rfl T_lim hT_meas
  refine ⟨(Y_u ⁻¹' S) ∩ F, (hY_meas hS_meas).inter hF_filt, ?_⟩
  filter_upwards [htc, hbd, htend] with ω htcω hbdω htendω
  have hT_eq : T_lim ω = min u (timeChange B σ x r ω) := by
    apply le_antisymm
    · exact ge_of_tendsto (htendω r u) (Filter.Eventually.of_forall fun m =>
        ciInf_le (OrderBot.bddBelow _) m)
    · exact le_ciInf fun m => (hbdω r u m).1
  change (ω ∈ (diffusion B σ x r ⁻¹' S) ∩ F) = (ω ∈ (Y_u ⁻¹' S) ∩ F)
  by_cases hFω : ω ∈ F
  · have hr_le : (r : ℝ≥0∞) ≤ clock B σ x ω u := le_trans (ENNReal.coe_le_coe.mpr hrs) hFω
    have htc_le : timeChange B σ x r ω ≤ u := (htcω.2.2.2.1 r u).mpr hr_le
    have hY_eq : Y_u ω = diffusion B σ x r ω := by
      dsimp only [Y_u, diffusion]
      rw [hT_eq, min_eq_right htc_le, min_eq_left htc_le]
    simp only [Set.mem_inter_iff, Set.mem_preimage, hFω, and_true, hY_eq]
  · simp only [Set.mem_inter_iff, hFω, and_false]
lemma stopped_diffusion_martingale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ r, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (x : ℝ) {R : ℝ} (hR : |x| < R) {s t : ℝ≥0} (hst : s ≤ t)
    {E : Set Ω} (hE : @MeasurableSet Ω (history (diffusion B σ x) s) E) :
    (∫ ω in E, (x + B (min (timeChange B σ x t ω) (exitTime B x (-R) R ω).toNNReal) ω) ∂P) =
      ∫ ω in E, (x + B (min (timeChange B σ x s ω) (exitTime B x (-R) R ω).toNNReal) ω) ∂P := by
  have hxa : -R ≤ x := by linarith [neg_abs_le x]
  have hxb : x ≤ R := by linarith [le_abs_self x]
  have hR_pos : 0 < R := lt_of_le_of_lt (abs_nonneg x) hR
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hfin_ae := exitTime_lt_top_ae hB hB_meas hB_cont hxa hxb
  have htc_ae := timeChange_properties_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hdy_bd := dyadicTimeStop_bounds_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hdy_tend := dyadicTimeStop_tendsto_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  have hEq_Mm : ∀ (M : ℝ≥0) (m : ℕ),
      (∫ ω in E, (x + B (min (dyadicTimeStop B σ x t M m ω) (stoppedExit B x (-R) R M ω)) ω) ∂P) =
        ∫ ω in E, (x + B (min (dyadicTimeStop B σ x s M m ω) (stoppedExit B x (-R) R M ω)) ω) ∂P := by
    intro M m
    let α : Ω → ℝ≥0 := fun ω => min (dyadicTimeStop B σ x s M m ω) (stoppedExit B x (-R) R M ω)
    let β : Ω → ℝ≥0 := fun ω => min (dyadicTimeStop B σ x t M m ω) (stoppedExit B x (-R) R M ω)
    have hαβ : ∀ ω, α ω ≤ β ω := fun ω => min_le_min_right _ (dyadicTimeStop_mono_t B σ x hst M m ω)
    have hβM : ∀ ω, β ω ≤ M := fun ω => le_trans (min_le_right _ _) (stoppedExit_le B x (-R) R M ω)
    have hα_st : ∀ u : ℝ≥0, @MeasurableSet Ω (browFilt B u) {ω | α ω ≤ u} := fun u => by
      have : {ω | α ω ≤ u} = {ω | dyadicTimeStop B σ x s M m ω ≤ u} ∪ {ω | stoppedExit B x (-R) R M ω ≤ u} := by
        ext ω; simp [α]
      rw [this]
      exact (measurableSet_dyadicTimeStop_le hB_cont hσ_meas x s M m u).union
        (measurableSet_stoppedExit_le hB_cont x (-R) R M u)
    have hβ_st : ∀ u : ℝ≥0, @MeasurableSet Ω (browFilt B u) {ω | β ω ≤ u} := fun u => by
      have : {ω | β ω ≤ u} = {ω | dyadicTimeStop B σ x t M m ω ≤ u} ∪ {ω | stoppedExit B x (-R) R M ω ≤ u} := by
        ext ω; simp [β]
      rw [this]
      exact (measurableSet_dyadicTimeStop_le hB_cont hσ_meas x t M m u).union
        (measurableSet_stoppedExit_le hB_cont x (-R) R M u)
    have hE_st : ∀ u : ℝ≥0, ∃ A : Set Ω, @MeasurableSet Ω (browFilt B u) A ∧
        (E ∩ {ω | α ω ≤ u} ∩ ({ω | β ω ≤ u} : Set Ω)ᶜ : Set Ω) =ᵐ[P] A := by
      intro u
      obtain ⟨A₀, hA₀_m, hA₀_ae⟩ := history_inter_le_browFilt hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x s u hE
      refine ⟨A₀ ∩ {ω | α ω ≤ u} ∩ ({ω | β ω ≤ u} : Set Ω)ᶜ,
        (hA₀_m.inter (hα_st u)).inter (hβ_st u).compl, ?_⟩
      filter_upwards [hA₀_ae, htc_ae, hdy_bd] with ω hA₀ω htcω hbdω
      change (ω ∈ E ∩ {ω' | α ω' ≤ u} ∩ ({ω' | β ω' ≤ u} : Set Ω)ᶜ) =
        (ω ∈ A₀ ∩ {ω' | α ω' ≤ u} ∩ ({ω' | β ω' ≤ u} : Set Ω)ᶜ)
      by_cases hwin : α ω ≤ u ∧ ¬ (β ω ≤ u)
      · have hu_lt_β : u < β ω := lt_of_not_ge hwin.2
        have hu_lt_stop : u < stoppedExit B x (-R) R M ω := lt_of_lt_of_le hu_lt_β (min_le_right _ _)
        have hu_lt_M : u < M := lt_of_lt_of_le hu_lt_stop (stoppedExit_le B x (-R) R M ω)
        have hdy_le_u : dyadicTimeStop B σ x s M m ω ≤ u := by
          rcases min_le_iff.mp hwin.1 with h1 | h2
          · exact h1
          · exact absurd h2 (not_le.mpr hu_lt_stop)
        have hmin_le : min M (timeChange B σ x s ω) ≤ u := le_trans (hbdω s M m).1 hdy_le_u
        have htc_le : timeChange B σ x s ω ≤ u := by
          rcases min_le_iff.mp hmin_le with hM_le | htc_l
          · exact absurd hM_le (not_le.mpr hu_lt_M)
          · exact htc_l
        have hs_clk : (s : ℝ≥0∞) ≤ clock B σ x ω u := (htcω.2.2.2.1 s u).mp htc_le
        have hEq_E : (ω ∈ E) = (ω ∈ A₀) := by
          have h1 : (ω ∈ E ∩ {ω' | (s : ℝ≥0∞) ≤ clock B σ x ω' u}) = (ω ∈ A₀) := hA₀ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hs_clk, and_true] at h1
          exact h1
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, hwin.1, hwin.2, not_false_eq_true, and_true, hEq_E]
      · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff]
        exact propext ⟨fun ⟨⟨_, h1⟩, h2⟩ => absurd ⟨h1, h2⟩ hwin, fun ⟨⟨_, h1⟩, h2⟩ => absurd ⟨h1, h2⟩ hwin⟩
    have hopt := brownian_optional_stopping hB hB_meas hB_cont M hαβ hβM hα_st hβ_st hE_st
    have hB_int : ∀ (τ : Ω → ℝ≥0), (∀ ω, τ ω ≤ M) →
        (∀ u, @MeasurableSet Ω (browFilt B u) {ω | τ ω ≤ u}) →
        IntegrableOn (fun ω => B (τ ω) ω) E P := fun τ hτM hτ_st => by
      have hm_τ : Measurable τ := measurable_of_Iic fun u => browFilt_le hB_meas u _ (hτ_st u)
      exact (integrable_B_stopped hB hB_meas hB_cont M hm_τ hτM).integrableOn
    rw [integral_add (integrable_const x).integrableOn (hB_int β hβM hβ_st),
      integral_add (integrable_const x).integrableOn (hB_int α (fun ω => le_trans (hαβ ω) (hβM ω)) hα_st), hopt]
  have hlim_m : ∀ (M : ℝ≥0) (u : ℝ≥0),
      Tendsto (fun m : ℕ => ∫ ω in E, (x + B (min (dyadicTimeStop B σ x u M m ω) (stoppedExit B x (-R) R M ω)) ω) ∂P) atTop
        (𝓝 (∫ ω in E, (x + B (min (min M (timeChange B σ x u ω)) (stoppedExit B x (-R) R M ω)) ω) ∂P)) := by
    intro M u
    refine tendsto_integral_of_dominated_convergence (fun _ => R) ?_ (integrable_const R) ?_ ?_
    · intro m
      have hmτ : Measurable (fun ω => min (dyadicTimeStop B σ x u M m ω) (stoppedExit B x (-R) R M ω)) :=
        (measurable_dyadicTimeStop hB_meas hB_cont hσ_meas x u M m).min
          (measurable_stoppedExit hB_meas hB_cont x (-R) R M)
      have hmX : Measurable (fun ω => x + B (min (dyadicTimeStop B σ x u M m ω) (stoppedExit B x (-R) R M ω)) ω) := by
        simpa [Function.comp_def, ← NNReal.coe_min, Real.toNNReal_coe] using
          ((measurable_B_uncurry hB_meas hB_cont).comp
            ((NNReal.continuous_coe.measurable.comp hmτ).prodMk measurable_id)).const_add x
      exact hmX.aestronglyMeasurable
    · intro m
      refine ae_restrict_of_ae ?_
      filter_upwards [hB0_ae] with ω hω0
      have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
      have hle : ((min (dyadicTimeStop B σ x u M m ω) (stoppedExit B x (-R) R M ω) : ℝ≥0) : ℝ≥0∞) ≤
          exitTime B x (-R) R ω :=
        le_trans (ENNReal.coe_le_coe.mpr (min_le_right _ _)) (by rw [coe_stoppedExit]; exact min_le_right _ _)
      rw [Real.norm_eq_abs]; exact abs_le.mpr (exitTime_Icc_of_le hB_cont h0 hle)
    · refine ae_restrict_of_ae ?_
      filter_upwards [hdy_tend] with ω hdt
      exact ((continuous_const.add (hB_cont ω)).tendsto _).comp ((hdt u M).min tendsto_const_nhds)
  have hEq_M : ∀ M : ℝ≥0,
      (∫ ω in E, (x + B (min (min M (timeChange B σ x t ω)) (stoppedExit B x (-R) R M ω)) ω) ∂P) =
        ∫ ω in E, (x + B (min (min M (timeChange B σ x s ω)) (stoppedExit B x (-R) R M ω)) ω) ∂P := by
    intro M
    have h1 := hlim_m M t
    have h2 := hlim_m M s
    simp_rw [hEq_Mm M] at h1
    exact tendsto_nhds_unique h1 h2
  have hlim_M : ∀ u : ℝ≥0,
      Tendsto (fun k : ℕ => ∫ ω in E, (x + B (min (min (k : ℝ≥0) (timeChange B σ x u ω)) (stoppedExit B x (-R) R (k : ℝ≥0) ω)) ω) ∂P) atTop
        (𝓝 (∫ ω in E, (x + B (min (timeChange B σ x u ω) (exitTime B x (-R) R ω).toNNReal) ω) ∂P)) := by
    intro u
    refine tendsto_integral_of_dominated_convergence (fun _ => R) ?_ (integrable_const R) ?_ ?_
    · intro k
      have htc_m := aemeasurable_timeChange hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x u
      have hmin_m : AEMeasurable (fun ω => min (min (k : ℝ≥0) (timeChange B σ x u ω)) (stoppedExit B x (-R) R (k : ℝ≥0) ω)) P :=
        (aemeasurable_const.min htc_m).min (measurable_stoppedExit hB_meas hB_cont x (-R) R k).aemeasurable
      have hX : AEMeasurable (fun ω => x + B (min (min (k : ℝ≥0) (timeChange B σ x u ω)) (stoppedExit B x (-R) R (k : ℝ≥0) ω)) ω) P := by
        have h1 := (measurable_B_uncurry hB_meas hB_cont).comp_aemeasurable
          ((NNReal.continuous_coe.measurable.comp_aemeasurable hmin_m).prodMk aemeasurable_id)
        simpa [Function.comp_def, ← NNReal.coe_min, Real.toNNReal_coe] using h1.const_add x
      exact hX.aestronglyMeasurable.restrict
    · intro k
      refine ae_restrict_of_ae ?_
      filter_upwards [hB0_ae] with ω hω0
      have h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R := by rw [hω0, add_zero]; exact ⟨hxa, hxb⟩
      have hle : ((min (min (k : ℝ≥0) (timeChange B σ x u ω)) (stoppedExit B x (-R) R (k : ℝ≥0) ω) : ℝ≥0) : ℝ≥0∞) ≤
          exitTime B x (-R) R ω :=
        le_trans (ENNReal.coe_le_coe.mpr (min_le_right _ _)) (by rw [coe_stoppedExit]; exact min_le_right _ _)
      rw [Real.norm_eq_abs]; exact abs_le.mpr (exitTime_Icc_of_le hB_cont h0 hle)
    · refine ae_restrict_of_ae ?_
      filter_upwards [hfin_ae] with ω hfin
      let k0 : ℕ := max (Nat.ceil (timeChange B σ x u ω : ℝ)) (Nat.ceil ((exitTime B x (-R) R ω).toNNReal : ℝ))
      refine tendsto_atTop_of_eventually_const (i₀ := k0) fun k hk => ?_
      have htc_le : timeChange B σ x u ω ≤ (k : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_left _ _) hk))
      have hex_le : (exitTime B x (-R) R ω).toNNReal ≤ (k : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))
      have hstop_eq : stoppedExit B x (-R) R (k : ℝ≥0) ω = (exitTime B x (-R) R ω).toNNReal := by
        apply ENNReal.coe_injective
        rw [coe_stoppedExit, ENNReal.coe_toNNReal hfin.ne, min_eq_right]
        calc exitTime B x (-R) R ω = ((exitTime B x (-R) R ω).toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal hfin.ne).symm
          _ ≤ ((k : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hex_le
      rw [min_eq_right htc_le, hstop_eq]
  have h1 := hlim_M t
  have h2 := hlim_M s
  simp_rw [hEq_M] at h1
  exact tendsto_nhds_unique h1 h2
lemma measurable_dyadicTimeStop_joint {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB_meas : ∀ r, Measurable (B r)) (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (x : ℝ) (M : ℝ≥0) (m : ℕ) :
    Measurable (fun p : ℝ × Ω => dyadicTimeStop B σ x p.1.toNNReal M m p.2) := by
  classical
  by_cases hM : M = 0
  · subst hM; simp [dyadicTimeStop]
  · let N : ℕ := 2 ^ m
    let h : ℝ≥0 := M / (2 : ℝ≥0) ^ m
    have hA_meas : ∀ j : ℕ, MeasurableSet {p : ℝ × Ω | (p.1.toNNReal : ℝ≥0∞) ≤ clock B σ x p.2 ((j : ℝ≥0) * h)} := fun j =>
      measurableSet_le (ENNReal.continuous_coe.measurable.comp (continuous_real_toNNReal.measurable.comp measurable_fst))
        (((measurable_browFilt_clock hB_cont hσ_meas x ((j : ℝ≥0) * h)).mono (browFilt_le hB_meas _) le_rfl).comp measurable_snd)
    refine measurable_of_Iic fun u => ?_
    by_cases hMu : M ≤ u
    · have : (fun p : ℝ × Ω => dyadicTimeStop B σ x p.1.toNNReal M m p.2) ⁻¹' Set.Iic u = Set.univ :=
        Set.eq_univ_of_forall fun p => le_trans (dyadicTimeStop_le_M B σ x p.1.toNNReal M m p.2) hMu
      rw [this]; exact MeasurableSet.univ
    · push Not at hMu
      have hh_pos : (0 : ℝ≥0) < h := div_pos (pos_of_ne_zero hM) (pow_pos two_pos m)
      have hNh : (N : ℝ≥0) * h = M := by
        dsimp only [N, h]; push_cast; field_simp [pow_ne_zero m (two_ne_zero : (2 : ℝ≥0) ≠ 0)]
      let k : ℕ := ⌊(u : ℝ) / (h : ℝ)⌋₊
      have hk_le_u : (k : ℝ≥0) * h ≤ u := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
        exact (le_div_iff₀ (NNReal.coe_pos.mpr hh_pos)).mp
          (Nat.floor_le (div_nonneg (NNReal.coe_nonneg u) (NNReal.coe_pos.mpr hh_pos).le))
      have hk_lt_N : k < N := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (le_trans (hNh ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hge) bot_le) hk_le_u) hMu
      have hle_iff : ∀ j : ℕ, (j : ℝ≥0) * h ≤ u ↔ j ≤ k := fun j =>
        ⟨fun hj => Nat.le_floor ((le_div_iff₀ (NNReal.coe_pos.mpr hh_pos)).mpr (by exact_mod_cast hj)),
         fun hj => le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) bot_le) hk_le_u⟩
      have hset : (fun p : ℝ × Ω => dyadicTimeStop B σ x p.1.toNNReal M m p.2) ⁻¹' Set.Iic u =
          {p : ℝ × Ω | (p.1.toNNReal : ℝ≥0∞) ≤ clock B σ x p.2 ((k : ℝ≥0) * h)} := by
        ext ⟨r, ω⟩
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, dyadicTimeStop, if_neg hM]
        split_ifs with hex
        · change (Nat.find hex : ℝ≥0) * h ≤ u ↔ _
          rw [hle_iff]
          constructor
          · intro hfind_le
            have hclk_mono : clock B σ x ω ((Nat.find hex : ℝ≥0) * h) ≤ clock B σ x ω ((k : ℝ≥0) * h) :=
              lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right
                (NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfind_le) bot_le))) le_rfl) le_rfl
            exact le_trans (Nat.find_spec hex).2 hclk_mono
          · intro htk; exact Nat.find_min' hex ⟨hk_lt_N.le, htk⟩
        · change (N : ℝ≥0) * h ≤ u ↔ _
          exact ⟨fun hNu => absurd ((hle_iff N).mp hNu) (not_le.mpr hk_lt_N),
            fun htk => absurd ⟨k, hk_lt_N.le, htk⟩ hex⟩
      rw [hset]
      exact hA_meas k
end
end M7

theorem OMA.solution : OMA.R_mo_228950_R1.H2 := by
  intro Ω _ P _ B σ hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact M6.integrable_diffusion_linear_bound hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  · intro u
    exact M6.aemeasurable_timeChange hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x u
  · let μt : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
    let diag : ℕ → ℝ × Ω → ℝ := fun m p =>
      Real.exp (-p.1) * (x + B (M6.dyadicTimeStop B σ x p.1.toNNReal (m : NNReal) m p.2) p.2)
    have hdiag_m : ∀ m : ℕ, AEMeasurable (diag m) (μt.prod P) := fun m => by
      have hm1 : Measurable (fun p : ℝ × Ω => M6.dyadicTimeStop B σ x p.1.toNNReal (m : NNReal) m p.2) :=
        M7.measurable_dyadicTimeStop_joint hB_meas hB_cont hσ_meas x (m : NNReal) m
      have hm2 : Measurable (fun p : ℝ × Ω => x + B (M6.dyadicTimeStop B σ x p.1.toNNReal (m : NNReal) m p.2) p.2) := by
        simpa [Function.comp_def, Real.toNNReal_coe] using
          ((M3.measurable_B_uncurry hB_meas hB_cont).comp
            ((NNReal.continuous_coe.measurable.comp hm1).prodMk measurable_snd)).const_add x
      exact ((Real.continuous_exp.measurable.comp measurable_fst.neg).mul hm2).aemeasurable
    refine (aemeasurable_of_tendsto_metrizable_ae Filter.atTop hdiag_m ?_).aestronglyMeasurable
    have hae_prod := (MeasureTheory.Measure.quasiMeasurePreserving_snd (μ := μt) (ν := P)).ae
      (M6.dyadicTimeStop_bounds_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x)
    filter_upwards [hae_prod] with ⟨r, ω⟩ hbd
    have hgeom : Filter.Tendsto (fun m : ℕ => (m : ℝ) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
      (tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)).congr fun m => by simp
    have hev_min : ∀ᶠ m : ℕ in Filter.atTop, min (m : NNReal) (M5.timeChange B σ x r.toNNReal ω) =
        M5.timeChange B σ x r.toNNReal ω := by
      refine Filter.eventually_atTop.mpr ⟨Nat.ceil (M5.timeChange B σ x r.toNNReal ω : ℝ), fun m hm => ?_⟩
      exact min_eq_right (by rw [← NNReal.coe_le_coe]; exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hm))
    have htc_tend : Filter.Tendsto (fun m : ℕ => M6.dyadicTimeStop B σ x r.toNNReal (m : NNReal) m ω)
        Filter.atTop (nhds (M5.timeChange B σ x r.toNNReal ω)) := by
      rw [← NNReal.tendsto_coe]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hgeom)
        (hev_min.mono fun m hm => by have h1 := (hbd r.toNNReal (m : NNReal) m).1; rw [hm] at h1; exact NNReal.coe_le_coe.mpr h1)
        (hev_min.mono fun m hm => by
          have h2 := (hbd r.toNNReal (m : NNReal) m).2
          dsimp only at h2
          have hm' : min ((m : NNReal) : ℝ) (M5.timeChange B σ x r.toNNReal ω : ℝ) =
              (M5.timeChange B σ x r.toNNReal ω : ℝ) := by rw [← NNReal.coe_min, hm]
          rw [hm'] at h2; simpa using h2)
    exact tendsto_const_nhds.mul (((continuous_const.add (hB_cont ω)).tendsto _).comp htc_tend)
  · have htc := M5.timeChange_properties_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
    have htop := M5.clock_tendsto_top_ae hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
    filter_upwards [htc, htop] with ω htcω htopω
    exact ⟨htcω.1, htcω.2.1, htcω.2.2.2.2.1, htopω⟩
  · intro R hR
    have hxa : -R ≤ x := by linarith [neg_abs_le x]
    have hxb : x ≤ R := by linarith [le_abs_self x]
    refine ⟨M4.exitTime_lt_top_ae hB hB_meas hB_cont hxa hxb,
      M4.measurable_exitTime hB_meas hB_cont x (-R) R,
      M5.measurable_clock_exitTime hB_meas hB_cont hσ_meas x (-R) R,
      fun s t hst E hE => M7.stopped_diffusion_martingale hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x hR hst hE⟩