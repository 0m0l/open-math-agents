import OMAReductions.R_mo_228950_R1
namespace MO228950.SturmLiouville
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
lemma isSLIVP_deriv_hasDerivAt_continuous {m u : ℝ → ℝ} {a b α β : ℝ}
    (hm_cont : Continuous m) (hu : IsSLIVP m a b α β u)
    {y : ℝ} (hy : y ∈ Set.Ioo a b) :
    HasDerivAt (fun t => β + 2 * ∫ z in a..t, m z * u z) (2 * m y * u y) y := by
  have hmu_cont : ContinuousOn (fun z => m z * u z) (Set.Icc a b) :=
    hm_cont.continuousOn.mul hu.1
  have hmu_at : ContinuousAt (fun z => m z * u z) y :=
    hmu_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)
  have hmu_sm : StronglyMeasurableAtFilter (fun z => m z * u z) (𝓝 y) volume :=
    (hmu_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy
  have hmu_int : IntervalIntegrable (fun z => m z * u z) volume a y :=
    (hmu_cont.mono (Set.Icc_subset_Icc le_rfl hy.2.le)).intervalIntegrable_of_Icc hy.1.le
  have h1 := intervalIntegral.integral_hasDerivAt_right hmu_int hmu_sm hmu_at
  have h2 := (h1.const_mul 2).const_add β
  simpa [mul_assoc] using h2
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
lemma sl_bvp_unique {m u v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_int : IntegrableOn m (Set.Icc a b) volume)
    (hu : IsSLSolOn m a b u) (hv : IsSLSolOn m a b v)
    (ha : u a = v a) (hb : u b = v b) :
    ∀ y ∈ Set.Icc a b, u y = v y := by
  obtain ⟨α1, β1, hu'⟩ := hu
  obtain ⟨α2, β2, hv'⟩ := hv
  have hα : α1 = α2 := by
    rw [← isSLIVP_at_left hab.le hu', ← isSLIVP_at_left hab.le hv', ha]
  subst hα
  have hdiff : IsSLIVP m a b 0 (β1 - β2) (fun y => u y - v y) := by
    simpa [sub_eq_add_neg] using sl_ivp_add hab.le hm_int hu' (sl_ivp_smul (-1) hv')
  have hβ : β1 = β2 := by
    rcases lt_trichotomy β1 β2 with hlt | heq | hgt
    · have hneg : IsSLIVP m a b 0 (β2 - β1) (fun y => v y - u y) := by
        simpa [sub_eq_add_neg] using sl_ivp_add hab.le hm_int hv' (sl_ivp_smul (-1) hu')
      have hge := sl_ivp_nonneg_ge hab.le hm_nonneg hm_int le_rfl (sub_nonneg.mpr hlt.le) hneg b
        (Set.right_mem_Icc.mpr hab.le)
      nlinarith [hb, hab, hlt]
    · exact heq
    · have hge := sl_ivp_nonneg_ge hab.le hm_nonneg hm_int le_rfl (sub_nonneg.mpr hgt.le) hdiff b
        (Set.right_mem_Icc.mpr hab.le)
      nlinarith [hb, hab, hgt]
  subst hβ
  exact sl_ivp_unique hab.le hm_nonneg hm_int hu' hv'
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
end MO228950.SturmLiouville
namespace MO228950.KotaniAsymptotics
open MeasureTheory Filter Topology MO228950.SturmLiouville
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
lemma sl_global_unique {m u v : ℝ → ℝ}
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume)
    {α β : ℝ}
    (hu_cont : Continuous u) (hu : ∀ y, u y = α + β * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * u z)
    (hv_cont : Continuous v) (hv : ∀ y, v y = α + β * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * v z) :
    ∀ y, u y = v y := by
  intro y
  by_cases hy0 : 0 ≤ y
  · have hu' : IsSLIVP m 0 y α β u := ⟨hu_cont.continuousOn, fun z _ => by simpa using hu z⟩
    have hv' : IsSLIVP m 0 y α β v := ⟨hv_cont.continuousOn, fun z _ => by simpa using hv z⟩
    exact sl_ivp_unique hy0 hm_nonneg (hm_loc 0 y) hu' hv' y ⟨hy0, le_rfl⟩
  · push Not at hy0
    have hny : 0 ≤ -y := by linarith
    have hu' : IsSLIVP (fun z => m (-z)) 0 (-y) α (-β) (fun z => u (-z)) := by
      refine ⟨(hu_cont.comp continuous_neg).continuousOn, fun z _ => ?_⟩
      simp only [sub_zero]
      have h := hu (-z)
      have hcomp : (∫ w in (0 : ℝ)..(-z), (-z - w) * m w * u w) =
          ∫ t in (0 : ℝ)..z, (z - t) * m (-t) * u (-t) := by
        have h1 := intervalIntegral.integral_comp_neg (fun w => (-z - w) * m w * u w) (a := 0) (b := z)
        simp only [neg_zero] at h1
        rw [intervalIntegral.integral_symm 0 (-z)] at h1
        have h2 : (∫ t in (0 : ℝ)..z, (z - t) * m (-t) * u (-t)) =
            -(∫ t in (0 : ℝ)..z, (-z - -t) * m (-t) * u (-t)) := by
          rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
        linarith
      rw [hcomp] at h; linarith
    have hv' : IsSLIVP (fun z => m (-z)) 0 (-y) α (-β) (fun z => v (-z)) := by
      refine ⟨(hv_cont.comp continuous_neg).continuousOn, fun z _ => ?_⟩
      simp only [sub_zero]
      have h := hv (-z)
      have hcomp : (∫ w in (0 : ℝ)..(-z), (-z - w) * m w * v w) =
          ∫ t in (0 : ℝ)..z, (z - t) * m (-t) * v (-t) := by
        have h1 := intervalIntegral.integral_comp_neg (fun w => (-z - w) * m w * v w) (a := 0) (b := z)
        simp only [neg_zero] at h1
        rw [intervalIntegral.integral_symm 0 (-z)] at h1
        have h2 : (∫ t in (0 : ℝ)..z, (z - t) * m (-t) * v (-t)) =
            -(∫ t in (0 : ℝ)..z, (-z - -t) * m (-t) * v (-t)) := by
          rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
        linarith
      rw [hcomp] at h; linarith
    have heq := sl_ivp_unique hny (fun z => hm_nonneg (-z)) (integrableOn_neg_loc hm_loc 0 (-y))
      hu' hv' (-y) ⟨hny, le_rfl⟩
    simpa using heq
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
lemma sl_wronskian_eq_one_continuous {m f0 f1 : ℝ → ℝ}
    (hm_cont : Continuous m)
    (hf0_cont : Continuous f0)
    (hf0 : ∀ y, f0 y = 1 + 0 * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * f0 z)
    (hf1_cont : Continuous f1)
    (hf1 : ∀ y, f1 y = 0 + 1 * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * f1 z) (y : ℝ) :
    f0 y * (1 + 2 * ∫ z in (0 : ℝ)..y, m z * f1 z) -
      (2 * ∫ z in (0 : ℝ)..y, m z * f0 z) * f1 y = 1 := by
  have hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume := fun a b =>
    hm_cont.continuousOn.integrableOn_Icc
  let f0' : ℝ → ℝ := fun t => 2 * ∫ z in (0 : ℝ)..t, m z * f0 z
  let f1' : ℝ → ℝ := fun t => 1 + 2 * ∫ z in (0 : ℝ)..t, m z * f1 z
  let W : ℝ → ℝ := fun t => f0 t * f1' t - f0' t * f1 t
  have hW_deriv : ∀ t, HasDerivAt W 0 t := by
    intro t
    have hd0 : HasDerivAt f0 (f0' t) t := by
      simpa [f0'] using sl_global_hasDerivAt hm_loc hf0_cont hf0 t
    have hd1 : HasDerivAt f1 (f1' t) t := sl_global_hasDerivAt hm_loc hf1_cont hf1 t
    have hmf0 : Continuous (fun z => m z * f0 z) := hm_cont.mul hf0_cont
    have hmf1 : Continuous (fun z => m z * f1 z) := hm_cont.mul hf1_cont
    have hd0' : HasDerivAt f0' (2 * m t * f0 t) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hmf0.intervalIntegrable 0 t)
        (hmf0.stronglyMeasurableAtFilter volume (𝓝 t)) hmf0.continuousAt
      simpa [f0', mul_assoc] using h1.const_mul 2
    have hd1' : HasDerivAt f1' (2 * m t * f1 t) t := by
      have h1 := intervalIntegral.integral_hasDerivAt_right (hmf1.intervalIntegrable 0 t)
        (hmf1.stronglyMeasurableAtFilter volume (𝓝 t)) hmf1.continuousAt
      simpa [f1', mul_assoc] using (h1.const_mul 2).const_add 1
    have hcomb := (hd0.mul hd1').sub (hd0'.mul hd1)
    have hzero : f0' t * f1' t + f0 t * (2 * m t * f1 t) - (2 * m t * f0 t * f1 t + f0' t * f1' t) = 0 := by ring
    exact hzero ▸ hcomb
  have hconst : W y = W 0 := is_const_of_deriv_eq_zero
    (fun t => (hW_deriv t).differentiableAt) (fun t => (hW_deriv t).deriv) y 0
  have hW0 : W 0 = 1 := by
    have h0 := hf0 0; have h1 := hf1 0
    simp [W, f0', f1', h0, h1]
  change W y = 1
  rw [hconst, hW0]
lemma sl_wronskian_eq_one {m f0 f1 : ℝ → ℝ}
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume)
    (hf0_cont : Continuous f0)
    (hf0 : ∀ y, f0 y = 1 + 0 * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * f0 z)
    (hf1_cont : Continuous f1)
    (hf1 : ∀ y, f1 y = 0 + 1 * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * f1 z) (y : ℝ) :
    f0 y * (1 + 2 * ∫ z in (0 : ℝ)..y, m z * f1 z) -
      (2 * ∫ z in (0 : ℝ)..y, m z * f0 z) * f1 y = 1 := by
  let R : ℝ := |y| + 1
  have hR : 0 ≤ R := by linarith [abs_nonneg y]
  have hy_mem : y ∈ Set.Icc (-R) R := abs_le.mp (by dsimp only [R]; linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
  obtain ⟨seq, hcont, hnn, htend⟩ := exists_continuous_nonneg_approx_L1 (a := -R) (b := R)
    (by linarith) hm_nonneg (hm_loc (-R) R)
  let D : ℕ → ℝ := fun n => ∫ z in (-R)..R, |seq n z - m z|
  have hD_nn : ∀ n, 0 ≤ D n := fun n =>
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
  have hM_int : 0 ≤ ∫ z in (-R)..R, m z :=
    intervalIntegral.integral_nonneg (by linarith) fun z _ => hm_nonneg z
  have hseq_int_le : ∀ n, (∫ z in (-R)..R, seq n z) ≤ (∫ z in (-R)..R, m z) + D n := by
    intro n
    have h1 : (∫ z in (-R)..R, seq n z) - (∫ z in (-R)..R, m z) =
        ∫ z in (-R)..R, (seq n z - m z) :=
      (intervalIntegral.integral_sub ((hcont n).intervalIntegrable (-R) R)
        (intervalIntegrable_on_sub (hm_loc (-R) R) (Set.left_mem_Icc.mpr (by linarith))
          (Set.right_mem_Icc.mpr (by linarith)))).symm
    have h2 : ∫ z in (-R)..R, (seq n z - m z) ≤ D n :=
      le_trans (le_abs_self _) (intervalIntegral.abs_integral_le_integral_abs (by linarith))
    linarith
  have hex0 : ∀ n, ∃ g0 : ℝ → ℝ, Continuous g0 ∧
      ∀ t, g0 t = 1 + 0 * t + 2 * ∫ z in (0 : ℝ)..t, (t - z) * seq n z * g0 z := fun n =>
    exists_global_sl (hnn n) (fun a b => (hcont n).continuousOn.integrableOn_Icc) 1 0
  have hex1 : ∀ n, ∃ g1 : ℝ → ℝ, Continuous g1 ∧
      ∀ t, g1 t = 0 + 1 * t + 2 * ∫ z in (0 : ℝ)..t, (t - z) * seq n z * g1 z := fun n =>
    exists_global_sl (hnn n) (fun a b => (hcont n).continuousOn.integrableOn_Icc) 0 1
  choose g0 hg0_cont hg0_eq using hex0
  choose g1 hg1_cont hg1_eq using hex1
  have hconv : ∀ (u : ℝ → ℝ) (gn : ℕ → ℝ → ℝ) (α β : ℝ),
      Continuous u → (∀ t, u t = α + β * t + 2 * ∫ z in (0 : ℝ)..t, (t - z) * m z * u z) →
      (∀ n, Continuous (gn n)) →
      (∀ n t, gn n t = α + β * t + 2 * ∫ z in (0 : ℝ)..t, (t - z) * seq n z * gn n z) →
      Tendsto (fun n => gn n y) atTop (𝓝 (u y)) ∧
      Tendsto (fun n => ∫ z in (0 : ℝ)..y, seq n z * gn n z) atTop (𝓝 (∫ z in (0 : ℝ)..y, m z * u z)) := by
    intro u gn α β hu_c hu_e hgn_c hgn_e
    obtain ⟨t0, _, hmax_u⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by linarith : -R ≤ R))
      hu_c.continuousOn.abs
    let Mu : ℝ := |u t0|
    have hMu_nn : 0 ≤ Mu := abs_nonneg _
    have hMu : ∀ t ∈ Set.Icc (-R) R, |u t| ≤ Mu := fun t ht => hmax_u ht
    let K : ℝ := 4 * R + 1
    have hK_nn : 0 ≤ K := by linarith
    have hunif : ∀ n, ∀ t ∈ Set.Icc (-R) R,
        |gn n t - u t| ≤ 2 * Real.exp (K * ((∫ z in (-R)..R, m z) + D n)) * (2 * R * Mu * D n) := by
      intro n t ht
      have hseq_sub_le : ∀ a b, -R ≤ a → a ≤ b → b ≤ R →
          (∫ z in a..b, seq n z) ≤ (∫ z in (-R)..R, m z) + D n := by
        intro a b ha hab hb
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          ((hcont n).intervalIntegrable (μ := volume) (-R) a) ((hcont n).intervalIntegrable (μ := volume) a b)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          ((hcont n).intervalIntegrable (μ := volume) (-R) b) ((hcont n).intervalIntegrable (μ := volume) b R)
        have hnn1 : 0 ≤ ∫ z in (-R)..a, seq n z :=
          intervalIntegral.integral_nonneg ha fun _ _ => hnn n _
        have hnn2 : 0 ≤ ∫ z in b..R, seq n z :=
          intervalIntegral.integral_nonneg hb fun _ _ => hnn n _
        linarith [hseq_int_le n]
      have hD_sub_le : ∀ a b, -R ≤ a → a ≤ b → b ≤ R →
          (∫ z in a..b, |seq n z - m z|) ≤ D n := by
        intro a b ha hab hb
        have habs_int : IntegrableOn (fun z => |seq n z - m z|) (Set.Icc (-R) R) volume :=
          ((hcont n).continuousOn.integrableOn_Icc.sub (hm_loc (-R) R)).abs
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_on_sub habs_int ⟨le_rfl, by linarith⟩ ⟨ha, by linarith⟩)
          (intervalIntegrable_on_sub habs_int ⟨ha, by linarith⟩ ⟨by linarith, hb⟩)
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_on_sub habs_int ⟨le_rfl, by linarith⟩ ⟨by linarith, hb⟩)
          (intervalIntegrable_on_sub habs_int ⟨by linarith, hb⟩ ⟨by linarith, le_rfl⟩)
        have hnn1 : 0 ≤ ∫ z in (-R)..a, |seq n z - m z| :=
          intervalIntegral.integral_nonneg ha fun _ _ => abs_nonneg _
        have hnn2 : 0 ≤ ∫ z in b..R, |seq n z - m z| :=
          intervalIntegral.integral_nonneg hb fun _ _ => abs_nonneg _
        linarith
      by_cases ht0 : 0 ≤ t
      · have hu_ivp : IsSLIVP m 0 R α β u :=
          ⟨hu_c.continuousOn, fun w _ => by simpa using hu_e w⟩
        have hgn_ivp : IsSLIVP (seq n) 0 R α β (gn n) :=
          ⟨(hgn_c n).continuousOn, fun w _ => by simpa using hgn_e n w⟩
        have hdist := sl_ivp_dist_le hR (hnn n) ((hcont n).continuousOn.integrableOn_Icc)
          (hm_loc 0 R) hgn_ivp hu_ivp (fun w hw => hMu w ⟨by linarith [hw.1], hw.2⟩) hMu_nn t ⟨ht0, ht.2⟩
        simp only [sub_self, abs_zero, zero_mul, add_zero, zero_add, sub_zero] at hdist
        have hexp : Real.exp (K * ∫ z in (0 : ℝ)..R, seq n z) ≤
            Real.exp (K * ((∫ z in (-R)..R, m z) + D n)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hseq_sub_le 0 R (by linarith) hR le_rfl) hK_nn)
        have hDle : ∫ z in (0 : ℝ)..R, |seq n z - m z| ≤ D n := hD_sub_le 0 R (by linarith) hR le_rfl
        have hfac1 : 0 ≤ 2 * R * Mu := by positivity
        have hfac2 : 0 ≤ 2 * Real.exp (K * ∫ z in (0 : ℝ)..R, seq n z) := by positivity
        have hmul1 : 2 * R * Mu * (∫ z in (0 : ℝ)..R, |seq n z - m z|) ≤ 2 * R * Mu * D n :=
          mul_le_mul_of_nonneg_left hDle hfac1
        have hnn_int : 0 ≤ ∫ z in (0 : ℝ)..R, |seq n z - m z| :=
          intervalIntegral.integral_nonneg hR fun _ _ => abs_nonneg _
        have hDn_nn := hD_nn n
        calc |gn n t - u t|
            ≤ 2 * Real.exp (K * ∫ z in (0 : ℝ)..R, seq n z) *
                (2 * R * Mu * ∫ z in (0 : ℝ)..R, |seq n z - m z|) := hdist
          _ ≤ 2 * Real.exp (K * ((∫ z in (-R)..R, m z) + D n)) * (2 * R * Mu * D n) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hmul1 (by positivity) (by positivity)
      · push Not at ht0
        have hnt : -t ∈ Set.Icc (0 : ℝ) R := ⟨by linarith, by linarith [ht.1]⟩
        have hu_ivp : IsSLIVP (fun z => m (-z)) 0 R α (-β) (fun z => u (-z)) := by
          refine ⟨(hu_c.comp continuous_neg).continuousOn, fun w _ => ?_⟩
          simp only [sub_zero]
          have h := hu_e (-w)
          have hcomp : (∫ z in (0 : ℝ)..(-w), (-w - z) * m z * u z) =
              ∫ z in (0 : ℝ)..w, (w - z) * m (-z) * u (-z) := by
            have h1 := intervalIntegral.integral_comp_neg (fun z => (-w - z) * m z * u z) (a := 0) (b := w)
            simp only [neg_zero] at h1
            rw [intervalIntegral.integral_symm 0 (-w)] at h1
            have h2 : (∫ z in (0 : ℝ)..w, (w - z) * m (-z) * u (-z)) =
                -(∫ z in (0 : ℝ)..w, (-w - -z) * m (-z) * u (-z)) := by
              rw [← intervalIntegral.integral_neg]; congr 1; funext z; ring
            linarith
          rw [hcomp] at h; linarith
        have hgn_ivp : IsSLIVP (fun z => seq n (-z)) 0 R α (-β) (fun z => gn n (-z)) := by
          refine ⟨((hgn_c n).comp continuous_neg).continuousOn, fun w _ => ?_⟩
          simp only [sub_zero]
          have h := hgn_e n (-w)
          have hcomp : (∫ z in (0 : ℝ)..(-w), (-w - z) * seq n z * gn n z) =
              ∫ z in (0 : ℝ)..w, (w - z) * seq n (-z) * gn n (-z) := by
            have h1 := intervalIntegral.integral_comp_neg (fun z => (-w - z) * seq n z * gn n z) (a := 0) (b := w)
            simp only [neg_zero] at h1
            rw [intervalIntegral.integral_symm 0 (-w)] at h1
            have h2 : (∫ z in (0 : ℝ)..w, (w - z) * seq n (-z) * gn n (-z)) =
                -(∫ z in (0 : ℝ)..w, (-w - -z) * seq n (-z) * gn n (-z)) := by
              rw [← intervalIntegral.integral_neg]; congr 1; funext z; ring
            linarith
          rw [hcomp] at h; linarith
        have hdist := sl_ivp_dist_le hR (fun z => hnn n (-z))
          (((hcont n).comp continuous_neg).continuousOn.integrableOn_Icc)
          (integrableOn_neg_loc hm_loc 0 R) hgn_ivp hu_ivp
          (fun w hw => hMu (-w) ⟨by linarith [hw.2], by linarith [hw.1]⟩) hMu_nn (-t) hnt
        simp only [neg_neg, sub_self, abs_zero, zero_mul, add_zero, zero_add, sub_zero] at hdist
        have hcomp1 : (∫ z in (0 : ℝ)..R, seq n (-z)) = ∫ z in (-R)..(0 : ℝ), seq n z := by
          simp [intervalIntegral.integral_comp_neg]
        have hcomp2 : (∫ z in (0 : ℝ)..R, |seq n (-z) - m (-z)|) =
            ∫ z in (-R)..(0 : ℝ), |seq n z - m z| := by
          simpa using intervalIntegral.integral_comp_neg (fun z => |seq n z - m z|) (a := 0) (b := R)
        rw [hcomp1, hcomp2] at hdist
        have hexp : Real.exp (K * ∫ z in (-R)..(0 : ℝ), seq n z) ≤
            Real.exp (K * ((∫ z in (-R)..R, m z) + D n)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hseq_sub_le (-R) 0 le_rfl (by linarith) hR) hK_nn)
        have hDle : ∫ z in (-R)..(0 : ℝ), |seq n z - m z| ≤ D n :=
          hD_sub_le (-R) 0 le_rfl (by linarith) hR
        have hfac1 : 0 ≤ 2 * R * Mu := by positivity
        have hmul1 : 2 * R * Mu * (∫ z in (-R)..(0 : ℝ), |seq n z - m z|) ≤ 2 * R * Mu * D n :=
          mul_le_mul_of_nonneg_left hDle hfac1
        have hnn_int : 0 ≤ ∫ z in (-R)..(0 : ℝ), |seq n z - m z| :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ => abs_nonneg _
        have hDn_nn := hD_nn n
        calc |gn n t - u t|
            ≤ 2 * Real.exp (K * ∫ z in (-R)..(0 : ℝ), seq n z) *
                (2 * R * Mu * ∫ z in (-R)..(0 : ℝ), |seq n z - m z|) := hdist
          _ ≤ 2 * Real.exp (K * ((∫ z in (-R)..R, m z) + D n)) * (2 * R * Mu * D n) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hmul1 (by positivity) (by positivity)
    let U : ℕ → ℝ := fun n => 2 * Real.exp (K * ((∫ z in (-R)..R, m z) + D n)) * (2 * R * Mu * D n)
    have hU_tend : Tendsto U atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => 2 * Real.exp (K * ((∫ z in (-R)..R, m z) + D n))) atTop
          (𝓝 (2 * Real.exp (K * ((∫ z in (-R)..R, m z) + 0)))) :=
        ((Real.continuous_exp.tendsto _).comp ((tendsto_const_nhds.add htend).const_mul K)).const_mul 2
      have h2 : Tendsto (fun n => 2 * R * Mu * D n) atTop (𝓝 0) := by
        simpa using htend.const_mul (2 * R * Mu)
      simpa using h1.mul h2
    refine ⟨?_, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by simpa [Real.norm_eq_abs] using hunif n y hy_mem) hU_tend
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hbound_int : ∀ n, |(∫ z in (0 : ℝ)..y, seq n z * gn n z) - (∫ z in (0 : ℝ)..y, m z * u z)| ≤
          ((∫ z in (-R)..R, m z) + D n) * U n + Mu * D n := by
        intro n
        have hint1 : IntervalIntegrable (fun z => seq n z * gn n z) volume 0 y :=
          ((hcont n).mul (hgn_c n)).intervalIntegrable 0 y
        have hint2 : IntervalIntegrable (fun z => m z * u z) volume 0 y :=
          intervalIntegrable_on_sub (isSLIVP_mul_integrableOn (hm_loc (-R) R) hu_c.continuousOn) h0_mem hy_mem
        rw [← intervalIntegral.integral_sub hint1 hint2]
        have hpt : ∀ z ∈ Set.uIcc (0 : ℝ) y,
            |seq n z * gn n z - m z * u z| ≤ seq n z * U n + Mu * |seq n z - m z| := by
          intro z hz
          have hz_mem : z ∈ Set.Icc (-R) R := Set.uIcc_subset_Icc h0_mem hy_mem hz
          have hsplit : seq n z * gn n z - m z * u z =
              seq n z * (gn n z - u z) + (seq n z - m z) * u z := by ring
          rw [hsplit]
          calc |seq n z * (gn n z - u z) + (seq n z - m z) * u z|
              ≤ |seq n z * (gn n z - u z)| + |(seq n z - m z) * u z| := abs_add_le _ _
            _ = seq n z * |gn n z - u z| + |seq n z - m z| * |u z| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (hnn n z)]
            _ ≤ seq n z * U n + |seq n z - m z| * Mu :=
                  add_le_add (mul_le_mul_of_nonneg_left (hunif n z hz_mem) (hnn n z))
                    (mul_le_mul_of_nonneg_left (hMu z hz_mem) (abs_nonneg _))
            _ = seq n z * U n + Mu * |seq n z - m z| := by ring
        have hbound_Icc : ∀ a b, -R ≤ a → a ≤ b → b ≤ R →
            (∫ z in a..b, (seq n z * U n + Mu * |seq n z - m z|)) ≤
              ((∫ z in (-R)..R, m z) + D n) * U n + Mu * D n := by
          intro a b ha hab hb
          have hintA : IntervalIntegrable (fun z => seq n z * U n) volume a b :=
            ((hcont n).intervalIntegrable a b).mul_const _
          have hintB : IntervalIntegrable (fun z => Mu * |seq n z - m z|) volume a b :=
            (intervalIntegrable_on_sub (((hcont n).continuousOn.integrableOn_Icc.sub
              (hm_loc (-R) R)).abs) ⟨ha, by linarith⟩ ⟨by linarith, hb⟩).const_mul _
          rw [intervalIntegral.integral_add hintA hintB,
            intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
          have h1 : (∫ z in a..b, seq n z) ≤ (∫ z in (-R)..R, m z) + D n := by
            have ha1 := intervalIntegral.integral_add_adjacent_intervals
              ((hcont n).intervalIntegrable (μ := volume) (-R) a) ((hcont n).intervalIntegrable (μ := volume) a b)
            have ha2 := intervalIntegral.integral_add_adjacent_intervals
              ((hcont n).intervalIntegrable (μ := volume) (-R) b) ((hcont n).intervalIntegrable (μ := volume) b R)
            have hnn1 : 0 ≤ ∫ z in (-R)..a, seq n z :=
              intervalIntegral.integral_nonneg ha fun _ _ => hnn n _
            have hnn2 : 0 ≤ ∫ z in b..R, seq n z :=
              intervalIntegral.integral_nonneg hb fun _ _ => hnn n _
            linarith [hseq_int_le n]
          have h2 : (∫ z in a..b, |seq n z - m z|) ≤ D n := by
            have habs_int : IntegrableOn (fun z => |seq n z - m z|) (Set.Icc (-R) R) volume :=
              ((hcont n).continuousOn.integrableOn_Icc.sub (hm_loc (-R) R)).abs
            have ha1 := intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_on_sub habs_int ⟨le_rfl, by linarith⟩ ⟨ha, by linarith⟩)
              (intervalIntegrable_on_sub habs_int ⟨ha, by linarith⟩ ⟨by linarith, hb⟩)
            have ha2 := intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_on_sub habs_int ⟨le_rfl, by linarith⟩ ⟨by linarith, hb⟩)
              (intervalIntegrable_on_sub habs_int ⟨by linarith, hb⟩ ⟨by linarith, le_rfl⟩)
            have hnn1 : 0 ≤ ∫ z in (-R)..a, |seq n z - m z| :=
              intervalIntegral.integral_nonneg ha fun _ _ => abs_nonneg _
            have hnn2 : 0 ≤ ∫ z in b..R, |seq n z - m z| :=
              intervalIntegral.integral_nonneg hb fun _ _ => abs_nonneg _
            linarith
          have hUn_nn : 0 ≤ U n := by have := hD_nn n; positivity
          exact add_le_add (mul_le_mul_of_nonneg_right h1 hUn_nn)
            (mul_le_mul_of_nonneg_left h2 hMu_nn)
        by_cases hy0 : 0 ≤ y
        · calc |∫ z in (0 : ℝ)..y, (seq n z * gn n z - m z * u z)|
              ≤ ∫ z in (0 : ℝ)..y, |seq n z * gn n z - m z * u z| :=
                intervalIntegral.abs_integral_le_integral_abs hy0
            _ ≤ ∫ z in (0 : ℝ)..y, (seq n z * U n + Mu * |seq n z - m z|) := by
                refine intervalIntegral.integral_mono_on hy0 (hint1.sub hint2).abs
                  (((hcont n).intervalIntegrable 0 y).mul_const _ |>.add
                    ((intervalIntegrable_on_sub (((hcont n).continuousOn.integrableOn_Icc.sub
                      (hm_loc (-R) R)).abs) h0_mem hy_mem).const_mul _)) fun z hz => ?_
                exact hpt z (by rwa [Set.uIcc_of_le hy0])
            _ ≤ ((∫ z in (-R)..R, m z) + D n) * U n + Mu * D n :=
                hbound_Icc 0 y (by linarith) hy0 hy_mem.2
        · push Not at hy0
          rw [intervalIntegral.integral_symm y 0, abs_neg]
          calc |∫ z in y..(0 : ℝ), (seq n z * gn n z - m z * u z)|
              ≤ ∫ z in y..(0 : ℝ), |seq n z * gn n z - m z * u z| :=
                intervalIntegral.abs_integral_le_integral_abs hy0.le
            _ ≤ ∫ z in y..(0 : ℝ), (seq n z * U n + Mu * |seq n z - m z|) := by
                refine intervalIntegral.integral_mono_on hy0.le (hint1.sub hint2).symm.abs
                  (((hcont n).intervalIntegrable y 0).mul_const _ |>.add
                    ((intervalIntegrable_on_sub (((hcont n).continuousOn.integrableOn_Icc.sub
                      (hm_loc (-R) R)).abs) hy_mem h0_mem).const_mul _)) fun z hz => ?_
                exact hpt z (by rwa [Set.uIcc_of_ge hy0.le])
            _ ≤ ((∫ z in (-R)..R, m z) + D n) * U n + Mu * D n :=
                hbound_Icc y 0 hy_mem.1 hy0.le hR
      have hlim : Tendsto (fun n => ((∫ z in (-R)..R, m z) + D n) * U n + Mu * D n) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => ((∫ z in (-R)..R, m z) + D n) * U n) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.add htend).mul hU_tend
        have h2 : Tendsto (fun n => Mu * D n) atTop (𝓝 0) := by simpa using htend.const_mul Mu
        simpa using h1.add h2
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun n => by simpa [Real.norm_eq_abs] using hbound_int n) hlim
  have ⟨h0_val, h0_int⟩ := hconv f0 g0 1 0 hf0_cont hf0 hg0_cont hg0_eq
  have ⟨h1_val, h1_int⟩ := hconv f1 g1 0 1 hf1_cont hf1 hg1_cont hg1_eq
  have hW_tend : Tendsto (fun n =>
      g0 n y * (1 + 2 * ∫ z in (0 : ℝ)..y, seq n z * g1 n z) -
        (2 * ∫ z in (0 : ℝ)..y, seq n z * g0 n z) * g1 n y) atTop
      (𝓝 (f0 y * (1 + 2 * ∫ z in (0 : ℝ)..y, m z * f1 z) -
        (2 * ∫ z in (0 : ℝ)..y, m z * f0 z) * f1 y)) :=
    (h0_val.mul (tendsto_const_nhds.add (h1_int.const_mul 2))).sub ((h0_int.const_mul 2).mul h1_val)
  have hW_one : ∀ n, g0 n y * (1 + 2 * ∫ z in (0 : ℝ)..y, seq n z * g1 n z) -
      (2 * ∫ z in (0 : ℝ)..y, seq n z * g0 n z) * g1 n y = 1 := fun n =>
    sl_wronskian_eq_one_continuous (hcont n) (hg0_cont n) (hg0_eq n) (hg1_cont n) (hg1_eq n) y
  exact tendsto_nhds_unique hW_tend (by simp [hW_one])
structure SLGlobalData (m : ℝ → ℝ) where
  f0 : ℝ → ℝ
  f1 : ℝ → ℝ
  hf0_cont : Continuous f0
  hf1_cont : Continuous f1
  hf0_eq : ∀ y, f0 y = 1 + 0 * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * f0 z
  hf1_eq : ∀ y, f1 y = 0 + 1 * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * f1 z
  LPlus : ℝ
  LMinus : ℝ
  hLPlus_pos : 0 < LPlus
  hLMinus_neg : LMinus < 0
  hq_tend_top : Tendsto (fun y => f1 y / f0 y) atTop (𝓝 LPlus)
  hq_tend_bot : Tendsto (fun y => f1 y / f0 y) atBot (𝓝 LMinus)
  hq_lt_top : ∀ y, f1 y / f0 y < LPlus
  hbot_lt_q : ∀ y, LMinus < f1 y / f0 y
  hf0_ge_one : ∀ y, 1 ≤ f0 y
def SLGlobalData.psi {m : ℝ → ℝ} (D : SLGlobalData m) (y : ℝ) : ℝ :=
  D.f1 y - D.LMinus * D.f0 y
def SLGlobalData.phi {m : ℝ → ℝ} (D : SLGlobalData m) (y : ℝ) : ℝ :=
  D.LPlus * D.f0 y - D.f1 y
def SLGlobalData.psi' {m : ℝ → ℝ} (D : SLGlobalData m) (y : ℝ) : ℝ :=
  1 + 2 * ∫ z in (0 : ℝ)..y, m z * D.psi z
lemma SLGlobalData.psi_pos {m : ℝ → ℝ} (D : SLGlobalData m) (y : ℝ) : 0 < D.psi y := by
  have hf0_pos : 0 < D.f0 y := lt_of_lt_of_le one_pos (D.hf0_ge_one y)
  have h := D.hbot_lt_q y
  rw [lt_div_iff₀ hf0_pos] at h
  dsimp only [SLGlobalData.psi]
  linarith
lemma SLGlobalData.phi_pos {m : ℝ → ℝ} (D : SLGlobalData m) (y : ℝ) : 0 < D.phi y := by
  have hf0_pos : 0 < D.f0 y := lt_of_lt_of_le one_pos (D.hf0_ge_one y)
  have h := D.hq_lt_top y
  rw [div_lt_iff₀ hf0_pos] at h
  dsimp only [SLGlobalData.phi]
  linarith
lemma SLGlobalData.psi_eq {m : ℝ → ℝ} (D : SLGlobalData m)
    (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) (y : ℝ) :
    D.psi y = (-D.LMinus) + 1 * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * D.psi z := by
  let R : ℝ := |y| + 1
  have hR : 0 ≤ R := by linarith [abs_nonneg y]
  have hy_mem : y ∈ Set.Icc (-R) R := abs_le.mp (by dsimp only [R]; linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
  have h1 := D.hf1_eq y
  have h0 := D.hf0_eq y
  have hi1 := intervalIntegrable_on_sub
    (isSLIVP_kernel_integrableOn (y := y) (hm_loc (-R) R) D.hf1_cont.continuousOn) h0_mem hy_mem
  have hi0 := intervalIntegrable_on_sub
    (isSLIVP_kernel_integrableOn (y := y) (hm_loc (-R) R) D.hf0_cont.continuousOn) h0_mem hy_mem
  have hsplit : (fun z => (y - z) * m z * D.psi z) =
      fun z => (y - z) * m z * D.f1 z - D.LMinus * ((y - z) * m z * D.f0 z) := by
    funext z; dsimp only [SLGlobalData.psi]; ring
  rw [hsplit, intervalIntegral.integral_sub hi1 (hi0.const_mul D.LMinus),
    intervalIntegral.integral_const_mul]
  dsimp only [SLGlobalData.psi]
  rw [h1, h0]; ring
lemma SLGlobalData.phi_eq {m : ℝ → ℝ} (D : SLGlobalData m)
    (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) (y : ℝ) :
    D.phi y = D.LPlus + (-1) * y + 2 * ∫ z in (0 : ℝ)..y, (y - z) * m z * D.phi z := by
  let R : ℝ := |y| + 1
  have hR : 0 ≤ R := by linarith [abs_nonneg y]
  have hy_mem : y ∈ Set.Icc (-R) R := abs_le.mp (by dsimp only [R]; linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith, hR⟩
  have h1 := D.hf1_eq y
  have h0 := D.hf0_eq y
  have hi1 := intervalIntegrable_on_sub
    (isSLIVP_kernel_integrableOn (y := y) (hm_loc (-R) R) D.hf1_cont.continuousOn) h0_mem hy_mem
  have hi0 := intervalIntegrable_on_sub
    (isSLIVP_kernel_integrableOn (y := y) (hm_loc (-R) R) D.hf0_cont.continuousOn) h0_mem hy_mem
  have hsplit : (fun z => (y - z) * m z * D.phi z) =
      fun z => D.LPlus * ((y - z) * m z * D.f0 z) - (y - z) * m z * D.f1 z := by
    funext z; dsimp only [SLGlobalData.phi]; ring
  rw [hsplit, intervalIntegral.integral_sub (hi0.const_mul D.LPlus) hi1,
    intervalIntegral.integral_const_mul]
  dsimp only [SLGlobalData.phi]
  rw [h1, h0]; ring
lemma SLGlobalData.psi_isSLSolOn {m : ℝ → ℝ} (D : SLGlobalData m)
    (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) {R : ℝ} (hR : 0 ≤ R) :
    IsSLSolOn m (-R) R D.psi := by
  have hcent : IsSLCentered m R (-D.LMinus) 1 D.psi :=
    ⟨(D.hf1_cont.sub (continuous_const.mul D.hf0_cont)).continuousOn, fun y _ => D.psi_eq hm_loc y⟩
  exact ⟨_, _, isSLIVP_of_centered hR (hm_loc (-R) R) hcent⟩
lemma SLGlobalData.phi_isSLSolOn {m : ℝ → ℝ} (D : SLGlobalData m)
    (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) {R : ℝ} (hR : 0 ≤ R) :
    IsSLSolOn m (-R) R D.phi := by
  have hcent : IsSLCentered m R D.LPlus (-1) D.phi :=
    ⟨((continuous_const.mul D.hf0_cont).sub D.hf1_cont).continuousOn, fun y _ => D.phi_eq hm_loc y⟩
  exact ⟨_, _, isSLIVP_of_centered hR (hm_loc (-R) R) hcent⟩
lemma SLGlobalData.psi_phi_indep {m : ℝ → ℝ} (D : SLGlobalData m)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) :
    D.psi 0 * D.phi 1 < D.psi 1 * D.phi 0 := by
  have h0_f0 : D.f0 0 = 1 := by simpa using D.hf0_eq 0
  have h0_f1 : D.f1 0 = 0 := by simpa using D.hf1_eq 0
  have hf0_1_pos : 0 < D.f0 1 := lt_of_lt_of_le one_pos (D.hf0_ge_one 1)
  have hf1_1_pos : 0 < D.f1 1 := by
    have hivp : IsSLIVP m 0 1 0 1 D.f1 := ⟨D.hf1_cont.continuousOn, fun y _ => by simpa using D.hf1_eq y⟩
    have hge := sl_ivp_nonneg_ge zero_le_one hm_nonneg (hm_loc 0 1) le_rfl zero_le_one hivp 1 ⟨zero_le_one, le_rfl⟩
    linarith
  have hpsi0 : D.psi 0 = -D.LMinus := by simp [SLGlobalData.psi, h0_f0, h0_f1]
  have hphi0 : D.phi 0 = D.LPlus := by simp [SLGlobalData.phi, h0_f0, h0_f1]
  rw [hpsi0, hphi0]
  dsimp only [SLGlobalData.psi, SLGlobalData.phi]
  have hdiff : (D.f1 1 - D.LMinus * D.f0 1) * D.LPlus - (-D.LMinus) * (D.LPlus * D.f0 1 - D.f1 1) =
      D.f1 1 * (D.LPlus - D.LMinus) := by ring
  have hpos : 0 < D.f1 1 * (D.LPlus - D.LMinus) :=
    mul_pos hf1_1_pos (by linarith [D.hLPlus_pos, D.hLMinus_neg])
  linarith
lemma exists_slGlobalData {m : ℝ → ℝ}
    (hm_pos : ∀ y, 0 < m y) (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) :
    Nonempty (SLGlobalData m) := by
  have hm_nn : ∀ y, 0 ≤ m y := fun y => (hm_pos y).le
  obtain ⟨f0, hf0_cont, hf0_eq⟩ := exists_global_sl hm_nn hm_loc 1 0
  obtain ⟨f1, hf1_cont, hf1_eq⟩ := exists_global_sl hm_nn hm_loc 0 1
  have hf0_ge_one : ∀ y, 1 ≤ f0 y := by
    intro y
    by_cases hy0 : 0 ≤ y
    · have hivp : IsSLIVP m 0 y 1 0 f0 := ⟨hf0_cont.continuousOn, fun z _ => by simpa using hf0_eq z⟩
      have := sl_ivp_nonneg_ge hy0 hm_nn (hm_loc 0 y) zero_le_one le_rfl hivp y ⟨hy0, le_rfl⟩
      linarith
    · push Not at hy0
      have hny : 0 ≤ -y := by linarith
      have hivp : IsSLIVP (fun z => m (-z)) 0 (-y) 1 0 (fun z => f0 (-z)) := by
        refine ⟨(hf0_cont.comp continuous_neg).continuousOn, fun z _ => ?_⟩
        simp only [sub_zero, zero_mul, add_zero]
        have h := hf0_eq (-z)
        simp only [zero_mul, add_zero] at h
        have hcomp : (∫ w in (0 : ℝ)..(-z), (-z - w) * m w * f0 w) =
            ∫ t in (0 : ℝ)..z, (z - t) * m (-t) * f0 (-t) := by
          have h1 := intervalIntegral.integral_comp_neg (fun w => (-z - w) * m w * f0 w) (a := 0) (b := z)
          simp only [neg_zero] at h1
          rw [intervalIntegral.integral_symm 0 (-z)] at h1
          have h2 : (∫ t in (0 : ℝ)..z, (z - t) * m (-t) * f0 (-t)) =
              -(∫ t in (0 : ℝ)..z, (-z - -t) * m (-t) * f0 (-t)) := by
            rw [← intervalIntegral.integral_neg]; congr 1; funext t; ring
          linarith
        rw [hcomp] at h; exact h
      have := sl_ivp_nonneg_ge hny (fun z => hm_nn (-z)) (integrableOn_neg_loc hm_loc 0 (-y))
        zero_le_one le_rfl hivp (-y) ⟨hny, le_rfl⟩
      simp only [neg_neg, zero_mul, add_zero] at this
      exact this
  let q : ℝ → ℝ := fun y => f1 y / f0 y
  have hq_deriv : ∀ y, HasDerivAt q ((f0 y)⁻¹ ^ 2) y := by
    intro y
    have hf0_pos : 0 < f0 y := lt_of_lt_of_le one_pos (hf0_ge_one y)
    have hd0 := sl_global_hasDerivAt hm_loc hf0_cont hf0_eq y
    have hd1 := sl_global_hasDerivAt hm_loc hf1_cont hf1_eq y
    have hdiv := hd1.div hd0 hf0_pos.ne'
    have hw := sl_wronskian_eq_one hm_nn hm_loc hf0_cont hf0_eq hf1_cont hf1_eq y
    have hnum : (1 + 2 * ∫ z in (0 : ℝ)..y, m z * f1 z) * f0 y -
        f1 y * (0 + 2 * ∫ z in (0 : ℝ)..y, m z * f0 z) = 1 := by linarith
    have heq : ((1 + 2 * ∫ z in (0 : ℝ)..y, m z * f1 z) * f0 y -
        f1 y * (0 + 2 * ∫ z in (0 : ℝ)..y, m z * f0 z)) / f0 y ^ 2 = (f0 y)⁻¹ ^ 2 := by
      rw [hnum, inv_pow, one_div]
    rwa [heq] at hdiv
  have hq_strict : StrictMono q :=
    strictMono_of_deriv_pos fun y => by
      rw [(hq_deriv y).deriv]
      exact pow_pos (inv_pos.mpr (lt_of_lt_of_le one_pos (hf0_ge_one y))) 2
  have hq_ftc : ∀ a b : ℝ, q b - q a = ∫ z in a..b, (f0 z)⁻¹ ^ 2 := by
    intro a b
    have hc : Continuous (fun z => (f0 z)⁻¹ ^ 2) :=
      (hf0_cont.inv₀ fun z => (lt_of_lt_of_le one_pos (hf0_ge_one z)).ne').pow 2
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hq_deriv z)
      (hc.intervalIntegrable a b)).symm
  let cPos : ℝ := 2 * ∫ z in (0 : ℝ)..1, m z
  have hcPos : 0 < cPos := mul_pos two_pos (integral_pos_of_pos zero_lt_one hm_pos (hm_loc 0 1))
  have hf0_lb_pos : ∀ z : ℝ, 1 ≤ z → cPos * (z - 1) ≤ f0 z := by
    intro z hz
    have h := hf0_eq z
    simp only [zero_mul, add_zero] at h
    have hi := isSLIVP_kernel_integrableOn (y := z) (hm_loc 0 z) hf0_cont.continuousOn
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_on_sub hi ⟨le_rfl, by linarith⟩ ⟨zero_le_one, hz⟩)
      (intervalIntegrable_on_sub hi ⟨zero_le_one, hz⟩ ⟨by linarith, le_rfl⟩)
    have hnn2 : 0 ≤ ∫ t in (1 : ℝ)..z, (z - t) * m t * f0 t :=
      intervalIntegral.integral_nonneg hz fun t ht =>
        mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hm_nn t)) (le_trans zero_le_one (hf0_ge_one t))
    have hlb1 : (z - 1) * (∫ t in (0 : ℝ)..1, m t) ≤ ∫ t in (0 : ℝ)..1, (z - t) * m t * f0 t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((intervalIntegrable_on_sub (hm_loc 0 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul _)
        (intervalIntegrable_on_sub hi ⟨le_rfl, by linarith⟩ ⟨zero_le_one, hz⟩) fun t ht => ?_
      have h1 : (z - 1) * m t ≤ (z - t) * m t :=
        mul_le_mul_of_nonneg_right (by linarith [ht.2]) (hm_nn t)
      have h2 : (z - t) * m t * 1 ≤ (z - t) * m t * f0 t :=
        mul_le_mul_of_nonneg_left (hf0_ge_one t) (mul_nonneg (by linarith [ht.2]) (hm_nn t))
      linarith
    dsimp only [cPos]; linarith
  have hq_bdd_above : BddAbove (Set.range q) := by
    refine ⟨q 2 + cPos⁻¹ ^ 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    by_cases hy2 : y ≤ 2
    · have : q y ≤ q 2 := hq_strict.monotone hy2
      have : 0 ≤ cPos⁻¹ ^ 2 := sq_nonneg _
      linarith
    · push Not at hy2
      have hsub := hq_ftc 2 y
      have hdom : (∫ z in (2 : ℝ)..y, (f0 z)⁻¹ ^ 2) ≤ cPos⁻¹ ^ 2 * ∫ z in (2 : ℝ)..y, (z - 1)⁻¹ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        have hc1 : ContinuousOn (fun z => (f0 z)⁻¹ ^ 2) (Set.Icc 2 y) :=
          ((hf0_cont.inv₀ fun z => (lt_of_lt_of_le one_pos (hf0_ge_one z)).ne').pow 2).continuousOn
        have hc2 : ContinuousOn (fun z => cPos⁻¹ ^ 2 * (z - 1)⁻¹ ^ 2) (Set.Icc 2 y) := by
          refine continuousOn_const.mul (ContinuousOn.pow ?_ 2)
          exact (continuousOn_id.sub continuousOn_const).inv₀ fun z hz => by
            change z - 1 ≠ 0; have : (2 : ℝ) ≤ z := hz.1; linarith
        refine intervalIntegral.integral_mono_on hy2.le
          (hc1.intervalIntegrable_of_Icc hy2.le) (hc2.intervalIntegrable_of_Icc hy2.le) fun z hz => ?_
        have hpos1 : 0 < cPos * (z - 1) := mul_pos hcPos (by linarith [hz.1])
        have hle := hf0_lb_pos z (by linarith [hz.1])
        have hinv : (f0 z)⁻¹ ≤ cPos⁻¹ * (z - 1)⁻¹ := by
          simpa [mul_inv, mul_comm] using inv_anti₀ hpos1 hle
        rw [← mul_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le one_pos (hf0_ge_one z)).le) hinv 2
      have hftc2 : (∫ z in (2 : ℝ)..y, (z - 1)⁻¹ ^ 2) = 1 - (y - 1)⁻¹ := by
        have hd : ∀ z ∈ Set.uIcc (2 : ℝ) y, HasDerivAt (fun w => -(w - 1)⁻¹) ((z - 1)⁻¹ ^ 2) z := by
          intro z hz
          rw [Set.uIcc_of_le hy2.le] at hz
          have hne : z - 1 ≠ 0 := by linarith [hz.1]
          have h1 : HasDerivAt (fun w => w - 1) 1 z := (hasDerivAt_id z).sub_const 1
          have h2 : HasDerivAt (fun w => (w - 1)⁻¹) (-(1 : ℝ) / (z - 1) ^ 2) z := h1.inv hne
          have heq : -(-(1 : ℝ) / (z - 1) ^ 2) = (z - 1)⁻¹ ^ 2 := by rw [inv_pow]; field_simp [hne]
          exact heq ▸ h2.neg
        have hc2 : ContinuousOn (fun z => (z - 1)⁻¹ ^ 2) (Set.Icc 2 y) :=
          ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz => by
            change z - 1 ≠ 0; have : (2 : ℝ) ≤ z := hz.1; linarith).pow 2
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable_of_Icc hy2.le)
        have hnorm : -(y - 1)⁻¹ - -(2 - 1 : ℝ)⁻¹ = 1 - (y - 1)⁻¹ := by norm_num; ring
        linarith
      have hle1 : (∫ z in (2 : ℝ)..y, (z - 1)⁻¹ ^ 2) ≤ 1 := by
        rw [hftc2]
        have : 0 < (y - 1)⁻¹ := inv_pos.mpr (by linarith)
        linarith
      have hmul : cPos⁻¹ ^ 2 * (∫ z in (2 : ℝ)..y, (z - 1)⁻¹ ^ 2) ≤ cPos⁻¹ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hle1 (sq_nonneg cPos⁻¹)
        linarith
      linarith
  let cNeg : ℝ := 2 * ∫ z in (-1 : ℝ)..0, m z
  have hcNeg : 0 < cNeg := mul_pos two_pos (integral_pos_of_pos (by norm_num) hm_pos (hm_loc (-1) 0))
  have hf0_lb_neg : ∀ z : ℝ, z ≤ -1 → cNeg * (-z - 1) ≤ f0 z := by
    intro z hz
    have h := hf0_eq z
    simp only [zero_mul, add_zero] at h
    have hi := isSLIVP_kernel_integrableOn (y := z) (hm_loc z 0) hf0_cont.continuousOn
    have hsymm : (∫ t in (0 : ℝ)..z, (z - t) * m t * f0 t) =
        ∫ t in z..(0 : ℝ), (t - z) * m t * f0 t := by
      rw [intervalIntegral.integral_symm z 0, ← intervalIntegral.integral_neg]
      congr 1; funext t; ring
    rw [hsymm] at h
    have hi' : IntegrableOn (fun t => (t - z) * m t * f0 t) (Set.Icc z 0) volume := by
      have hc : ContinuousOn (fun t => (t - z) * f0 t) (Set.Icc z 0) :=
        (continuousOn_id.sub continuousOn_const).mul hf0_cont.continuousOn
      exact ((hm_loc z 0).mul_continuousOn hc isCompact_Icc).congr_fun (fun t _ => by ring) measurableSet_Icc
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_on_sub hi' ⟨le_rfl, by linarith⟩ ⟨hz, by norm_num⟩)
      (intervalIntegrable_on_sub hi' ⟨hz, by norm_num⟩ ⟨by linarith, le_rfl⟩)
    have hnn1 : 0 ≤ ∫ t in z..(-1 : ℝ), (t - z) * m t * f0 t :=
      intervalIntegral.integral_nonneg hz fun t ht =>
        mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (hm_nn t)) (le_trans zero_le_one (hf0_ge_one t))
    have hlb2 : (-z - 1) * (∫ t in (-1 : ℝ)..0, m t) ≤ ∫ t in (-1 : ℝ)..0, (t - z) * m t * f0 t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((intervalIntegrable_on_sub (hm_loc (-1) 0) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩).const_mul _)
        (intervalIntegrable_on_sub hi' ⟨hz, by norm_num⟩ ⟨by linarith, le_rfl⟩) fun t ht => ?_
      have h1 : (-z - 1) * m t ≤ (t - z) * m t :=
        mul_le_mul_of_nonneg_right (by linarith [ht.1]) (hm_nn t)
      have h2 : (t - z) * m t * 1 ≤ (t - z) * m t * f0 t :=
        mul_le_mul_of_nonneg_left (hf0_ge_one t) (mul_nonneg (by linarith [ht.1]) (hm_nn t))
      linarith
    dsimp only [cNeg]; linarith
  have hq_bdd_below : BddBelow (Set.range q) := by
    refine ⟨q (-2) - cNeg⁻¹ ^ 2, ?_⟩
    rintro _ ⟨y, rfl⟩
    by_cases hy2 : -2 ≤ y
    · have : q (-2) ≤ q y := hq_strict.monotone hy2
      have : 0 ≤ cNeg⁻¹ ^ 2 := sq_nonneg _
      linarith
    · push Not at hy2
      have hsub := hq_ftc y (-2)
      have hdom : (∫ z in y..(-2 : ℝ), (f0 z)⁻¹ ^ 2) ≤ cNeg⁻¹ ^ 2 * ∫ z in y..(-2 : ℝ), (-z - 1)⁻¹ ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        have hc1 : ContinuousOn (fun z => (f0 z)⁻¹ ^ 2) (Set.Icc y (-2)) :=
          ((hf0_cont.inv₀ fun z => (lt_of_lt_of_le one_pos (hf0_ge_one z)).ne').pow 2).continuousOn
        have hc2 : ContinuousOn (fun z => cNeg⁻¹ ^ 2 * (-z - 1)⁻¹ ^ 2) (Set.Icc y (-2)) := by
          refine continuousOn_const.mul (ContinuousOn.pow ?_ 2)
          exact (continuousOn_id.neg.sub continuousOn_const).inv₀ fun z hz => by
            change -z - 1 ≠ 0; have : z ≤ (-2 : ℝ) := hz.2; linarith
        refine intervalIntegral.integral_mono_on hy2.le
          (hc1.intervalIntegrable_of_Icc hy2.le) (hc2.intervalIntegrable_of_Icc hy2.le) fun z hz => ?_
        have hpos1 : 0 < cNeg * (-z - 1) := mul_pos hcNeg (by linarith [hz.2])
        have hle := hf0_lb_neg z (by linarith [hz.2])
        have hinv : (f0 z)⁻¹ ≤ cNeg⁻¹ * (-z - 1)⁻¹ := by
          simpa [mul_inv, mul_comm] using inv_anti₀ hpos1 hle
        rw [← mul_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr (lt_of_lt_of_le one_pos (hf0_ge_one z)).le) hinv 2
      have hftc2 : (∫ z in y..(-2 : ℝ), (-z - 1)⁻¹ ^ 2) = 1 - (-y - 1)⁻¹ := by
        have hd : ∀ z ∈ Set.uIcc y (-2 : ℝ), HasDerivAt (fun w => (-w - 1)⁻¹) ((-z - 1)⁻¹ ^ 2) z := by
          intro z hz
          rw [Set.uIcc_of_le hy2.le] at hz
          have hne : -z - 1 ≠ 0 := by linarith [hz.2]
          have h1 : HasDerivAt (fun w => -w - 1) (-1) z := (hasDerivAt_id z).neg.sub_const 1
          have h2 : HasDerivAt (fun w => (-w - 1)⁻¹) (-(-1 : ℝ) / (-z - 1) ^ 2) z := h1.inv hne
          have heq : -(-1 : ℝ) / (-z - 1) ^ 2 = (-z - 1)⁻¹ ^ 2 := by rw [inv_pow]; field_simp [hne]
          exact heq ▸ h2
        have hc2 : ContinuousOn (fun z => (-z - 1)⁻¹ ^ 2) (Set.Icc y (-2)) :=
          ((continuousOn_id.neg.sub continuousOn_const).inv₀ fun z hz => by
            change -z - 1 ≠ 0; have : z ≤ (-2 : ℝ) := hz.2; linarith).pow 2
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable_of_Icc hy2.le)
        have hnorm : (-(-2 : ℝ) - 1)⁻¹ - (-y - 1)⁻¹ = 1 - (-y - 1)⁻¹ := by norm_num
        linarith
      have hle1 : (∫ z in y..(-2 : ℝ), (-z - 1)⁻¹ ^ 2) ≤ 1 := by
        rw [hftc2]
        have : 0 < (-y - 1)⁻¹ := inv_pos.mpr (by linarith)
        linarith
      have hmul : cNeg⁻¹ ^ 2 * (∫ z in y..(-2 : ℝ), (-z - 1)⁻¹ ^ 2) ≤ cNeg⁻¹ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hle1 (sq_nonneg cNeg⁻¹)
        linarith
      linarith
  let LPlus : ℝ := ⨆ y : ℝ, q y
  let LMinus : ℝ := ⨅ y : ℝ, q y
  have hq_top : Tendsto q atTop (𝓝 LPlus) := tendsto_atTop_ciSup hq_strict.monotone hq_bdd_above
  have hq_bot : Tendsto q atBot (𝓝 LMinus) := tendsto_atBot_ciInf hq_strict.monotone hq_bdd_below
  have hq_lt_top : ∀ y, q y < LPlus := fun y =>
    lt_of_lt_of_le (hq_strict (by linarith : y < y + 1)) (le_ciSup hq_bdd_above (y + 1))
  have hbot_lt_q : ∀ y, LMinus < q y := fun y =>
    lt_of_le_of_lt (ciInf_le hq_bdd_below (y - 1)) (hq_strict (by linarith : y - 1 < y))
  have hq0 : q 0 = 0 := by
    have h0 : f0 0 = 1 := by simpa using hf0_eq 0
    have h1 : f1 0 = 0 := by simpa using hf1_eq 0
    simp [q, h0, h1]
  exact ⟨{
    f0 := f0
    f1 := f1
    hf0_cont := hf0_cont
    hf1_cont := hf1_cont
    hf0_eq := hf0_eq
    hf1_eq := hf1_eq
    LPlus := LPlus
    LMinus := LMinus
    hLPlus_pos := hq0 ▸ hq_lt_top 0
    hLMinus_neg := hq0 ▸ hbot_lt_q 0
    hq_tend_top := hq_top
    hq_tend_bot := hq_bot
    hq_lt_top := hq_lt_top
    hbot_lt_q := hbot_lt_q
    hf0_ge_one := hf0_ge_one
  }⟩
lemma SLGlobalData.psi_ratio_bot_zero {m : ℝ → ℝ} (D : SLGlobalData m) :
    Tendsto (fun R : ℝ => D.psi (-R) / D.phi (-R)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun R : ℝ => -R) atTop atBot := tendsto_neg_atTop_atBot
  have hq := D.hq_tend_bot.comp hneg
  have hnum : Tendsto (fun R : ℝ => D.f1 (-R) / D.f0 (-R) - D.LMinus) atTop (𝓝 0) := by
    simpa [sub_self] using hq.sub (tendsto_const_nhds (x := D.LMinus))
  have hden : Tendsto (fun R : ℝ => D.LPlus - D.f1 (-R) / D.f0 (-R)) atTop (𝓝 (D.LPlus - D.LMinus)) :=
    (tendsto_const_nhds (x := D.LPlus)).sub hq
  have hne : D.LPlus - D.LMinus ≠ 0 := by linarith [D.hLPlus_pos, D.hLMinus_neg]
  have hdiv : Tendsto (fun R : ℝ => (D.f1 (-R) / D.f0 (-R) - D.LMinus) /
      (D.LPlus - D.f1 (-R) / D.f0 (-R))) atTop (𝓝 0) := by
    have h := hnum.div hden hne
    rw [zero_div] at h
    exact h
  refine hdiv.congr fun R => ?_
  have hf0_ne : D.f0 (-R) ≠ 0 := (lt_of_lt_of_le one_pos (D.hf0_ge_one (-R))).ne'
  dsimp only [SLGlobalData.psi, SLGlobalData.phi]
  field_simp [hf0_ne]
lemma SLGlobalData.phi_ratio_top_zero {m : ℝ → ℝ} (D : SLGlobalData m) :
    Tendsto (fun R : ℝ => D.phi R / D.psi R) atTop (𝓝 0) := by
  have hnum : Tendsto (fun R : ℝ => D.LPlus - D.f1 R / D.f0 R) atTop (𝓝 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := D.LPlus)).sub D.hq_tend_top
  have hden : Tendsto (fun R : ℝ => D.f1 R / D.f0 R - D.LMinus) atTop (𝓝 (D.LPlus - D.LMinus)) :=
    D.hq_tend_top.sub (tendsto_const_nhds (x := D.LMinus))
  have hne : D.LPlus - D.LMinus ≠ 0 := by linarith [D.hLPlus_pos, D.hLMinus_neg]
  have hdiv : Tendsto (fun R : ℝ => (D.LPlus - D.f1 R / D.f0 R) /
      (D.f1 R / D.f0 R - D.LMinus)) atTop (𝓝 0) := by
    have h := hnum.div hden hne
    rw [zero_div] at h
    exact h
  refine hdiv.congr fun R => ?_
  have hf0_ne : D.f0 R ≠ 0 := (lt_of_lt_of_le one_pos (D.hf0_ge_one R)).ne'
  dsimp only [SLGlobalData.psi, SLGlobalData.phi]
  field_simp [hf0_ne]
lemma SLGlobalData.pPlus_eq_formula {m : ℝ → ℝ} (D : SLGlobalData m)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume)
    {R : ℝ} (hR : 0 < R) {p : ℝ → ℝ}
    (hp_sol : IsSLSolOn m (-R) R p) (hpL : p (-R) = 0) (hpR : p R = 1)
    {x : ℝ} (hx : x ∈ Set.Icc (-R) R) :
    p x = (D.psi x - (D.psi (-R) / D.phi (-R)) * D.phi x) /
      (D.psi R - (D.psi (-R) / D.phi (-R)) * D.phi R) := by
  have hphiL_pos : 0 < D.phi (-R) := D.phi_pos (-R)
  have hpsiR_pos : 0 < D.psi R := D.psi_pos R
  have hden_pos : 0 < D.psi R - (D.psi (-R) / D.phi (-R)) * D.phi R := by
    have hq_lt : D.f1 (-R) / D.f0 (-R) < D.f1 R / D.f0 R := by
      have hlt : -R < R := by linarith
      have hd : ∀ t, HasDerivAt (fun y => D.f1 y / D.f0 y) ((D.f0 t)⁻¹ ^ 2) t := by
        intro t
        have hf0_pos : 0 < D.f0 t := lt_of_lt_of_le one_pos (D.hf0_ge_one t)
        have hd0 := sl_global_hasDerivAt hm_loc D.hf0_cont D.hf0_eq t
        have hd1 := sl_global_hasDerivAt hm_loc D.hf1_cont D.hf1_eq t
        have hdiv := hd1.div hd0 hf0_pos.ne'
        have hw := sl_wronskian_eq_one hm_nonneg hm_loc D.hf0_cont D.hf0_eq D.hf1_cont D.hf1_eq t
        have heq : ((1 + 2 * ∫ z in (0 : ℝ)..t, m z * D.f1 z) * D.f0 t -
            D.f1 t * (0 + 2 * ∫ z in (0 : ℝ)..t, m z * D.f0 z)) / D.f0 t ^ 2 = (D.f0 t)⁻¹ ^ 2 := by
          have hnum : (1 + 2 * ∫ z in (0 : ℝ)..t, m z * D.f1 z) * D.f0 t -
              D.f1 t * (0 + 2 * ∫ z in (0 : ℝ)..t, m z * D.f0 z) = 1 := by linarith
          rw [hnum, inv_pow, one_div]
        rwa [heq] at hdiv
      exact strictMono_of_deriv_pos (fun t => by
        rw [(hd t).deriv]; exact pow_pos (inv_pos.mpr (lt_of_lt_of_le one_pos (D.hf0_ge_one t))) 2) hlt
    have hf0L_pos : 0 < D.f0 (-R) := lt_of_lt_of_le one_pos (D.hf0_ge_one (-R))
    have hf0R_pos : 0 < D.f0 R := lt_of_lt_of_le one_pos (D.hf0_ge_one R)
    have hmul : D.psi (-R) * D.phi R < D.psi R * D.phi (-R) := by
      have h1 : (D.f1 R / D.f0 R - D.LMinus) * (D.LPlus - D.f1 (-R) / D.f0 (-R)) -
          (D.f1 (-R) / D.f0 (-R) - D.LMinus) * (D.LPlus - D.f1 R / D.f0 R) =
          (D.LPlus - D.LMinus) * (D.f1 R / D.f0 R - D.f1 (-R) / D.f0 (-R)) := by ring
      have hpos : 0 < (D.LPlus - D.LMinus) * (D.f1 R / D.f0 R - D.f1 (-R) / D.f0 (-R)) :=
        mul_pos (by linarith [D.hLPlus_pos, D.hLMinus_neg]) (sub_pos.mpr hq_lt)
      have h2 := mul_pos hpos (mul_pos hf0L_pos hf0R_pos)
      have h3 : ((D.f1 R / D.f0 R - D.LMinus) * (D.LPlus - D.f1 (-R) / D.f0 (-R)) -
          (D.f1 (-R) / D.f0 (-R) - D.LMinus) * (D.LPlus - D.f1 R / D.f0 R)) *
          (D.f0 (-R) * D.f0 R) = D.psi R * D.phi (-R) - D.psi (-R) * D.phi R := by
        dsimp only [SLGlobalData.psi, SLGlobalData.phi]
        field_simp [hf0L_pos.ne', hf0R_pos.ne']
      linarith
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hphiL_pos]
    exact hmul
  let α : ℝ := -(D.psi (-R) / D.phi (-R))
  let c : ℝ := (D.psi R + α * D.phi R)⁻¹
  let q : ℝ → ℝ := fun y => c * (D.psi y + α * D.phi y)
  have hq_sol : IsSLSolOn m (-R) R q := by
    obtain ⟨a1, b1, hpsi⟩ := D.psi_isSLSolOn hm_loc hR.le
    obtain ⟨a2, b2, hphi⟩ := D.phi_isSLSolOn hm_loc hR.le
    exact ⟨_, _, sl_ivp_smul c (sl_ivp_add (by linarith) (hm_loc (-R) R) hpsi (sl_ivp_smul α hphi))⟩
  have hqL : q (-R) = 0 := by
    simp only [q, α]
    have : D.psi (-R) + -(D.psi (-R) / D.phi (-R)) * D.phi (-R) = 0 := by
      field_simp [hphiL_pos.ne']; ring
    rw [this, mul_zero]
  have hqR : q R = 1 := by
    have hne : D.psi R + α * D.phi R ≠ 0 := by dsimp only [α]; linarith
    simp [q, c, hne]
  have heq := sl_bvp_unique (by linarith : -R < R) hm_nonneg (hm_loc (-R) R) hp_sol hq_sol
    (by rw [hpL, hqL]) (by rw [hpR, hqR]) x hx
  rw [heq]
  simp only [q, c, α]
  ring
lemma SLGlobalData.pMinus_eq_formula {m : ℝ → ℝ} (D : SLGlobalData m)
    (hm_nonneg : ∀ y, 0 ≤ m y) (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume)
    {R : ℝ} (hR : 0 < R) {p : ℝ → ℝ}
    (hp_sol : IsSLSolOn m (-R) R p) (hpL : p (-R) = 1) (hpR : p R = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (-R) R) :
    p x = (D.phi x - (D.phi R / D.psi R) * D.psi x) /
      (D.phi (-R) - (D.phi R / D.psi R) * D.psi (-R)) := by
  have hpsiR_pos : 0 < D.psi R := D.psi_pos R
  have hphiL_pos : 0 < D.phi (-R) := D.phi_pos (-R)
  have hden_pos : 0 < D.phi (-R) - (D.phi R / D.psi R) * D.psi (-R) := by
    have hq_lt : D.f1 (-R) / D.f0 (-R) < D.f1 R / D.f0 R := by
      have hlt : -R < R := by linarith
      have hd : ∀ t, HasDerivAt (fun y => D.f1 y / D.f0 y) ((D.f0 t)⁻¹ ^ 2) t := by
        intro t
        have hf0_pos : 0 < D.f0 t := lt_of_lt_of_le one_pos (D.hf0_ge_one t)
        have hd0 := sl_global_hasDerivAt hm_loc D.hf0_cont D.hf0_eq t
        have hd1 := sl_global_hasDerivAt hm_loc D.hf1_cont D.hf1_eq t
        have hdiv := hd1.div hd0 hf0_pos.ne'
        have hw := sl_wronskian_eq_one hm_nonneg hm_loc D.hf0_cont D.hf0_eq D.hf1_cont D.hf1_eq t
        have heq : ((1 + 2 * ∫ z in (0 : ℝ)..t, m z * D.f1 z) * D.f0 t -
            D.f1 t * (0 + 2 * ∫ z in (0 : ℝ)..t, m z * D.f0 z)) / D.f0 t ^ 2 = (D.f0 t)⁻¹ ^ 2 := by
          have hnum : (1 + 2 * ∫ z in (0 : ℝ)..t, m z * D.f1 z) * D.f0 t -
              D.f1 t * (0 + 2 * ∫ z in (0 : ℝ)..t, m z * D.f0 z) = 1 := by linarith
          rw [hnum, inv_pow, one_div]
        rwa [heq] at hdiv
      exact strictMono_of_deriv_pos (fun t => by
        rw [(hd t).deriv]; exact pow_pos (inv_pos.mpr (lt_of_lt_of_le one_pos (D.hf0_ge_one t))) 2) hlt
    have hf0L_pos : 0 < D.f0 (-R) := lt_of_lt_of_le one_pos (D.hf0_ge_one (-R))
    have hf0R_pos : 0 < D.f0 R := lt_of_lt_of_le one_pos (D.hf0_ge_one R)
    have hmul : D.phi R * D.psi (-R) < D.phi (-R) * D.psi R := by
      have h1 : (D.f1 R / D.f0 R - D.LMinus) * (D.LPlus - D.f1 (-R) / D.f0 (-R)) -
          (D.f1 (-R) / D.f0 (-R) - D.LMinus) * (D.LPlus - D.f1 R / D.f0 R) =
          (D.LPlus - D.LMinus) * (D.f1 R / D.f0 R - D.f1 (-R) / D.f0 (-R)) := by ring
      have hpos : 0 < (D.LPlus - D.LMinus) * (D.f1 R / D.f0 R - D.f1 (-R) / D.f0 (-R)) :=
        mul_pos (by linarith [D.hLPlus_pos, D.hLMinus_neg]) (sub_pos.mpr hq_lt)
      have h2 := mul_pos hpos (mul_pos hf0L_pos hf0R_pos)
      have h3 : ((D.f1 R / D.f0 R - D.LMinus) * (D.LPlus - D.f1 (-R) / D.f0 (-R)) -
          (D.f1 (-R) / D.f0 (-R) - D.LMinus) * (D.LPlus - D.f1 R / D.f0 R)) *
          (D.f0 (-R) * D.f0 R) = D.phi (-R) * D.psi R - D.phi R * D.psi (-R) := by
        dsimp only [SLGlobalData.psi, SLGlobalData.phi]
        field_simp [hf0L_pos.ne', hf0R_pos.ne']
      linarith
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ hpsiR_pos]
    exact hmul
  let α : ℝ := -(D.phi R / D.psi R)
  let c : ℝ := (D.phi (-R) + α * D.psi (-R))⁻¹
  let q : ℝ → ℝ := fun y => c * (D.phi y + α * D.psi y)
  have hq_sol : IsSLSolOn m (-R) R q := by
    obtain ⟨a1, b1, hphi⟩ := D.phi_isSLSolOn hm_loc hR.le
    obtain ⟨a2, b2, hpsi⟩ := D.psi_isSLSolOn hm_loc hR.le
    exact ⟨_, _, sl_ivp_smul c (sl_ivp_add (by linarith) (hm_loc (-R) R) hphi (sl_ivp_smul α hpsi))⟩
  have hqR : q R = 0 := by
    simp only [q, α]
    have : D.phi R + -(D.phi R / D.psi R) * D.psi R = 0 := by
      field_simp [hpsiR_pos.ne']; ring
    rw [this, mul_zero]
  have hqL : q (-R) = 1 := by
    have hne : D.phi (-R) + α * D.psi (-R) ≠ 0 := by dsimp only [α]; linarith
    simp [q, c, hne]
  have heq := sl_bvp_unique (by linarith : -R < R) hm_nonneg (hm_loc (-R) R) hp_sol hq_sol
    (by rw [hpL, hqL]) (by rw [hpR, hqR]) x hx
  rw [heq]
  simp only [q, c, α]
  ring
lemma SLGlobalData.exists_cPlus {m : ℝ → ℝ} (D : SLGlobalData m)
    (hm_meas : Measurable m) (hm_nonneg : ∀ y, 0 ≤ m y)
    (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) :
    ∃ cPlus : ℝ, 0 ≤ cPlus ∧
      Tendsto (fun R : ℝ => R / D.psi R) atTop (𝓝 cPlus) ∧
      (cPlus = 0 ↔ (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (y * m y)) = ∞) := by
  have hpsi_cont : Continuous D.psi := D.hf1_cont.sub (continuous_const.mul D.hf0_cont)
  have hpsi_deriv : ∀ y, HasDerivAt D.psi (D.psi' y) y := fun y =>
    sl_global_hasDerivAt hm_loc hpsi_cont (D.psi_eq hm_loc) y
  have hpsi'_mono : ∀ {a b : ℝ}, a ≤ b → D.psi' a ≤ D.psi' b := by
    intro a b hab
    have hmu := isSLIVP_mul_integrableOn (hm_loc (min 0 a) (max 0 b)) hpsi_cont.continuousOn
    have ha : a ∈ Set.Icc (min 0 a) (max 0 b) := ⟨min_le_right _ _, le_trans hab (le_max_right _ _)⟩
    have hb : b ∈ Set.Icc (min 0 a) (max 0 b) := ⟨le_trans (min_le_right _ _) hab, le_max_right _ _⟩
    have h0 : (0 : ℝ) ∈ Set.Icc (min 0 a) (max 0 b) := ⟨min_le_left _ _, le_max_left _ _⟩
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_on_sub hmu h0 ha) (intervalIntegrable_on_sub hmu ha hb)
    have hnn : 0 ≤ ∫ z in a..b, m z * D.psi z :=
      intervalIntegral.integral_nonneg hab fun z _ => mul_nonneg (hm_nonneg z) (D.psi_pos z).le
    dsimp only [SLGlobalData.psi']
    linarith
  have hpsi'_ge_one : ∀ y : ℝ, 0 ≤ y → 1 ≤ D.psi' y := by
    intro y hy
    have h0 : D.psi' 0 = 1 := by simp [SLGlobalData.psi']
    exact h0 ▸ hpsi'_mono hy
  have hpsi_ftc : ∀ {a b : ℝ}, a ≤ b → D.psi b - D.psi a = ∫ t in a..b, D.psi' t := by
    intro a b hab
    have hcont' : ContinuousOn D.psi' (Set.Icc a b) := by
      have h0 := min 0 a; have h1 := max 0 b
      have hmu := isSLIVP_mul_integrableOn (hm_loc (min 0 a) (max 0 b)) hpsi_cont.continuousOn
      have hc0 := continuousOn_primitive_Icc (show min 0 a ≤ max 0 b by
        exact le_trans (min_le_left _ _) (le_max_left _ _)) hmu
      have hsub : Set.Icc a b ⊆ Set.Icc (min 0 a) (max 0 b) :=
        Set.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)
      have heq : Set.EqOn D.psi' (fun t => 1 + 2 * ((∫ z in (min 0 a)..t, m z * D.psi z) -
          (∫ z in (min 0 a)..(0 : ℝ), m z * D.psi z))) (Set.Icc a b) := by
        intro t ht
        have hmt : t ∈ Set.Icc (min 0 a) (max 0 b) := hsub ht
        have hm0 : (0 : ℝ) ∈ Set.Icc (min 0 a) (max 0 b) := ⟨min_le_left _ _, le_max_left _ _⟩
        have hml : min 0 a ∈ Set.Icc (min 0 a) (max 0 b) :=
          ⟨le_rfl, le_trans (min_le_left _ _) (le_max_left _ _)⟩
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_on_sub hmu hml hm0) (intervalIntegrable_on_sub hmu hm0 hmt)
        dsimp only [SLGlobalData.psi']; linarith
      exact (continuousOn_const.add (continuousOn_const.mul (hc0.sub continuousOn_const))).mono hsub
        |>.congr heq
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hpsi_deriv t)
      (hcont'.intervalIntegrable_of_Icc (μ := volume) hab)).symm
  have hpsi_ge_linear : ∀ y : ℝ, 0 ≤ y → y ≤ D.psi y := by
    intro y hy
    have hftc := hpsi_ftc hy
    have hcont' : ContinuousOn D.psi' (Set.Icc 0 y) :=
      continuousOn_const.add (continuousOn_const.mul
        (continuousOn_primitive_Icc hy (isSLIVP_mul_integrableOn (hm_loc 0 y) hpsi_cont.continuousOn)))
    have hge : y ≤ ∫ t in (0 : ℝ)..y, D.psi' t := by
      have h1 := intervalIntegral.integral_mono_on hy intervalIntegrable_const
        (hcont'.intervalIntegrable_of_Icc (μ := volume) hy) (fun t ht => hpsi'_ge_one t ht.1)
      simpa using h1
    have hpsi0_pos : 0 < D.psi 0 := D.psi_pos 0
    linarith
  let tailInt : ℝ → ℝ := fun R => ∫ z in (1 : ℝ)..R, z * m z
  have htail_mono : ∀ {a b : ℝ}, 1 ≤ a → a ≤ b → tailInt a ≤ tailInt b := by
    intro a b ha hab
    have hi : IntegrableOn (fun z => z * m z) (Set.Icc 1 b) volume :=
      (hm_loc 1 b).continuousOn_mul continuousOn_id isCompact_Icc
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_on_sub hi ⟨le_rfl, le_trans ha hab⟩ ⟨ha, hab⟩)
      (intervalIntegrable_on_sub hi ⟨ha, hab⟩ ⟨le_trans ha hab, le_rfl⟩)
    have hnn : 0 ≤ ∫ z in a..b, z * m z :=
      intervalIntegral.integral_nonneg hab fun z hz => mul_nonneg (by linarith [hz.1]) (hm_nonneg z)
    dsimp only [tailInt]; linarith
  have htail_iff : (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (y * m y)) = ∞ ↔
      ¬ BddAbove (Set.range fun R : Set.Ici (1 : ℝ) => tailInt R.val) := by
    have hunion : Set.Ioi (1 : ℝ) = ⋃ n : ℕ, Set.Ioc (1 : ℝ) ((n : ℝ) + 1) := by
      ext y; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hy; refine ⟨Nat.ceil y, hy, ?_⟩; have := Nat.le_ceil y; linarith
      · rintro ⟨_, hy, _⟩; exact hy
    have hlint_eq : (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (y * m y)) =
        ⨆ n : ℕ, ENNReal.ofReal (tailInt ((n : ℝ) + 1)) := by
      have hmono_set : Monotone (fun n : ℕ => Set.Ioc (1 : ℝ) ((n : ℝ) + 1)) := fun i j hij =>
        Set.Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hij 1)
      have hind_eq : ∀ y : ℝ, Set.indicator (Set.Ioi (1 : ℝ)) (fun z => ENNReal.ofReal (z * m z)) y =
          ⨆ n : ℕ, Set.indicator (Set.Ioc (1 : ℝ) ((n : ℝ) + 1)) (fun z => ENNReal.ofReal (z * m z)) y := by
        intro y
        by_cases hy : y ∈ Set.Ioi (1 : ℝ)
        · rw [Set.indicator_of_mem hy]
          apply le_antisymm
          · refine le_iSup_of_le (Nat.ceil y) ?_
            have hy1 : 1 < y := hy
            have hmem : y ∈ Set.Ioc (1 : ℝ) ((Nat.ceil y : ℝ) + 1) :=
              ⟨hy1, by have := Nat.le_ceil y; linarith⟩
            rw [Set.indicator_of_mem hmem]
          · refine iSup_le fun n => ?_
            by_cases hyn : y ∈ Set.Ioc (1 : ℝ) ((n : ℝ) + 1)
            · rw [Set.indicator_of_mem hyn]
            · rw [Set.indicator_of_notMem hyn]; exact bot_le
        · rw [Set.indicator_of_notMem hy]
          exact le_antisymm bot_le (iSup_le fun n => by
            rw [Set.indicator_of_notMem (fun h => hy h.1)])
      have hmeas_fn : Measurable (fun z => ENNReal.ofReal (z * m z)) :=
        ENNReal.measurable_ofReal.comp (measurable_id.mul hm_meas)
      rw [← lintegral_indicator measurableSet_Ioi]
      simp_rw [hind_eq]
      rw [lintegral_iSup
        (fun n => hmeas_fn.indicator measurableSet_Ioc)
        (fun i j hij y => by
          by_cases hy : y ∈ Set.Ioc (1 : ℝ) ((i : ℝ) + 1)
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hmono_set hij hy)]
          · rw [Set.indicator_of_notMem hy]; exact bot_le)]
      congr 1; funext n
      rw [lintegral_indicator measurableSet_Ioc]
      have hle : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hi : IntegrableOn (fun z => z * m z) (Set.Ioc 1 ((n : ℝ) + 1)) volume :=
        ((hm_loc 1 ((n : ℝ) + 1)).continuousOn_mul continuousOn_id isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 1 ((n : ℝ) + 1))] (fun z => z * m z) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
        exact mul_nonneg (by linarith [hz.1]) (hm_nonneg z)
      rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, ← intervalIntegral.integral_of_le hle]
    rw [hlint_eq]
    constructor
    · intro htop ⟨M, hM⟩
      have hle : (⨆ n : ℕ, ENNReal.ofReal (tailInt ((n : ℝ) + 1))) ≤ ENNReal.ofReal M :=
        iSup_le fun n => ENNReal.ofReal_le_ofReal (hM ⟨⟨(n : ℝ) + 1, by
          show (1 : ℝ) ≤ (n : ℝ) + 1; linarith [Nat.cast_nonneg (α := ℝ) n]⟩, rfl⟩)
      rw [htop] at hle
      exact absurd (top_le_iff.mp hle) ENNReal.ofReal_ne_top
    · intro hnot
      rw [iSup_eq_top]
      intro b hb
      have hb_ne : b ≠ ⊤ := lt_top_iff_ne_top.mp hb
      let M : ℝ := b.toReal
      have hM_eq : b = ENNReal.ofReal M := (ENNReal.ofReal_toReal hb_ne).symm
      have hnot_ub : ¬ (∀ R : Set.Ici (1 : ℝ), tailInt R.val ≤ M + 1) :=
        fun h => hnot ⟨M + 1, by rintro _ ⟨R, rfl⟩; exact h R⟩
      push Not at hnot_ub
      obtain ⟨R, hR⟩ := hnot_ub
      let n : ℕ := Nat.ceil R.val
      have hRn : R.val ≤ (n : ℝ) + 1 := by have := Nat.le_ceil R.val; linarith
      have hlt : M < tailInt ((n : ℝ) + 1) := lt_of_lt_of_le (by linarith) (htail_mono R.property hRn)
      refine ⟨n, ?_⟩
      rw [hM_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt)).mpr hlt
  have hbdd_iff : BddAbove (Set.range fun y : Set.Ici (0 : ℝ) => D.psi' y.val) ↔
      BddAbove (Set.range fun R : Set.Ici (1 : ℝ) => tailInt R.val) := by
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M / 2, ?_⟩
      rintro _ ⟨⟨R, hR⟩, rfl⟩
      have hR1 : (1 : ℝ) ≤ R := hR
      have hmu := isSLIVP_mul_integrableOn (hm_loc 0 R) hpsi_cont.continuousOn
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_on_sub hmu ⟨le_rfl, by linarith⟩ ⟨zero_le_one, hR1⟩)
        (intervalIntegrable_on_sub hmu ⟨zero_le_one, hR1⟩ ⟨by linarith, le_rfl⟩)
      have hnn01 : 0 ≤ ∫ z in (0 : ℝ)..1, m z * D.psi z :=
        intervalIntegral.integral_nonneg zero_le_one fun z _ => mul_nonneg (hm_nonneg z) (D.psi_pos z).le
      have hmono : tailInt R ≤ ∫ z in (1 : ℝ)..R, m z * D.psi z := by
        have hi1 : IntervalIntegrable (fun z => z * m z) volume 1 R :=
          intervalIntegrable_on_sub ((hm_loc 1 R).continuousOn_mul continuousOn_id isCompact_Icc)
            ⟨le_rfl, hR1⟩ ⟨hR1, le_rfl⟩
        refine intervalIntegral.integral_mono_on hR1 hi1
          (intervalIntegrable_on_sub hmu ⟨zero_le_one, hR1⟩ ⟨by linarith, le_rfl⟩) fun z hz => ?_
        have hle := hpsi_ge_linear z (by linarith [hz.1])
        calc z * m z = m z * z := mul_comm _ _
          _ ≤ m z * D.psi z := mul_le_mul_of_nonneg_left hle (hm_nonneg z)
      have hpsi'R : D.psi' R ≤ M := hM ⟨⟨R, by show (0 : ℝ) ≤ R; linarith⟩, rfl⟩
      dsimp only [SLGlobalData.psi'] at hpsi'R
      linarith
    · rintro ⟨Mtail, hMtail⟩
      have hMtail_nn : 0 ≤ Mtail := by
        have h1 : tailInt 1 ≤ Mtail := hMtail ⟨⟨1, Set.self_mem_Ici⟩, rfl⟩
        have h0 : tailInt 1 = 0 := intervalIntegral.integral_same
        linarith
      let A0 : ℝ := D.psi 1 + D.psi' 1
      have hA0_pos : 0 < A0 := by linarith [D.psi_pos 1, hpsi'_ge_one 1 zero_le_one]
      let Hbound : ℝ := 2 * A0 * Real.exp (4 * Mtail)
      refine ⟨D.psi' 1 + 2 * Hbound * Mtail, ?_⟩
      rintro _ ⟨⟨R, hR0⟩, rfl⟩
      by_cases hR1 : R ≤ 1
      · have hle := hpsi'_mono hR1
        have hnn : 0 ≤ 2 * Hbound * Mtail := by positivity
        linarith
      · push Not at hR1
        have hivp0R : IsSLIVP m 0 R (-D.LMinus) 1 D.psi :=
          ⟨hpsi_cont.continuousOn, fun y _ => by simpa using D.psi_eq hm_loc y⟩
        have hshift := sl_ivp_shift (by linarith : (0 : ℝ) ≤ R) ⟨zero_le_one, hR1.le⟩ (hm_loc 0 R) hivp0R
        let g : ℝ → ℝ := fun z => z * m z
        have hg_nn : ∀ z, 0 ≤ (if 1 ≤ z then g z else 0) := fun z => by
          split_ifs with h; exact mul_nonneg (by linarith) (hm_nonneg z); exact le_rfl
        have hg_int : IntegrableOn g (Set.Icc 1 R) volume :=
          (hm_loc 1 R).continuousOn_mul continuousOn_id isCompact_Icc
        have hG_cont : ContinuousOn tailInt (Set.Icc 1 R) := continuousOn_primitive_Icc hR1.le hg_int
        let h : ℝ → ℝ := fun y => D.psi y / y
        have hh_cont : ContinuousOn h (Set.Icc 1 R) :=
          hpsi_cont.continuousOn.div continuousOn_id fun y hy => by linarith [hy.1]
        let W : ℝ → ℝ := fun y => Real.exp (-(4 * tailInt y)) * h y
        have hW_cont : ContinuousOn W (Set.Icc 1 R) :=
          (Real.continuous_exp.comp_continuousOn (hG_cont.const_mul 4).neg).mul hh_cont
        obtain ⟨y0, hy0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hR1.le) hW_cont
        let S : ℝ := W y0
        have hS_nn : 0 ≤ S := mul_nonneg (Real.exp_pos _).le (div_nonneg (D.psi_pos y0).le (by linarith [hy0.1]))
        have hhy0_le : h y0 ≤ A0 + 2 * ∫ z in (1 : ℝ)..y0, g z * h z := by
          have h1 := hshift.2 y0 hy0
          have hy0_pos : 0 < y0 := by linarith [hy0.1]
          have hI_le : (∫ z in (1 : ℝ)..y0, (y0 - z) * m z * D.psi z) ≤
              y0 * ∫ z in (1 : ℝ)..y0, g z * h z := by
            rw [← intervalIntegral.integral_const_mul]
            have hi1 := isSLIVP_kernel_integrable (hm_loc 1 R) hpsi_cont.continuousOn hR1.le hy0
            have hi2 : IntervalIntegrable (fun z => y0 * (g z * h z)) volume 1 y0 :=
              (intervalIntegrable_on_sub (hg_int.mul_continuousOn hh_cont isCompact_Icc)
                ⟨le_rfl, hR1.le⟩ hy0).const_mul y0
            refine intervalIntegral.integral_mono_on hy0.1 hi1 hi2 fun z hz => ?_
            have hz_pos : 0 < z := by linarith [hz.1]
            have hgh : g z * h z = m z * D.psi z := by
              dsimp only [g, h]; field_simp [hz_pos.ne']
            rw [hgh]
            have hyz : y0 - z ≤ y0 := by linarith [hz.1]
            have hnn : 0 ≤ m z * D.psi z := mul_nonneg (hm_nonneg z) (D.psi_pos z).le
            calc (y0 - z) * m z * D.psi z = (y0 - z) * (m z * D.psi z) := by ring
              _ ≤ y0 * (m z * D.psi z) := mul_le_mul_of_nonneg_right hyz hnn
          have hdiv1 : D.psi 1 / y0 ≤ D.psi 1 := div_le_self (D.psi_pos 1).le hy0.1
          have hdiv2 : D.psi' 1 * (y0 - 1) / y0 ≤ D.psi' 1 := by
            rw [div_le_iff₀ hy0_pos]
            nlinarith [hpsi'_ge_one 1 zero_le_one]
          have hshift_eq : D.psi y0 = D.psi 1 + D.psi' 1 * (y0 - 1) +
              2 * ∫ z in (1 : ℝ)..y0, (y0 - z) * m z * D.psi z := by
            simpa [SLGlobalData.psi'] using h1
          have hdiv_all : D.psi y0 / y0 = D.psi 1 / y0 + D.psi' 1 * (y0 - 1) / y0 +
              2 * ((∫ z in (1 : ℝ)..y0, (y0 - z) * m z * D.psi z) / y0) := by
            rw [hshift_eq]; ring
          have hdiv3 : (∫ z in (1 : ℝ)..y0, (y0 - z) * m z * D.psi z) / y0 ≤
              ∫ z in (1 : ℝ)..y0, g z * h z := by
            rw [div_le_iff₀ hy0_pos]; linarith
          dsimp only [h, A0]; linarith
        have hS_le : S ≤ A0 + (1 / 2 : ℝ) * S := by
          let gPos : ℝ → ℝ := fun z => if 1 ≤ z then z * m z else 0
          have hgPos_nn : ∀ z, 0 ≤ gPos z := fun z => by
            dsimp only [gPos]; split_ifs with h; exact mul_nonneg (by linarith) (hm_nonneg z); exact le_rfl
          have hgPos_eq : Set.EqOn gPos g (Set.Icc 1 R) := fun z hz => if_pos hz.1
          have hgPos_int : IntegrableOn gPos (Set.Icc 1 R) volume :=
            hg_int.congr_fun (fun z hz => (hgPos_eq hz).symm) measurableSet_Icc
          have hF_eq : ∀ z ∈ Set.Icc 1 R, (∫ t in (1 : ℝ)..z, gPos t) = tailInt z := fun z hz =>
            intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le hz.1] at ht; exact hgPos_eq ⟨ht.1, le_trans ht.2 hz.2⟩
          have hpt : ∀ z ∈ Set.Icc 1 y0, g z * h z ≤ S * (gPos z * Real.exp (4 * ∫ t in (1 : ℝ)..z, gPos t)) := by
            intro z hz
            have hzR : z ∈ Set.Icc 1 R := ⟨hz.1, le_trans hz.2 hy0.2⟩
            have hhz : h z ≤ S * Real.exp (4 * tailInt z) := by
              have hmul := mul_le_mul_of_nonneg_right (hmax hzR) (Real.exp_pos (4 * tailInt z)).le
              have hcancel : Real.exp (-(4 * tailInt z)) * h z * Real.exp (4 * tailInt z) = h z := by
                rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
              simpa [W, hcancel] using hmul
            rw [hF_eq z hzR, hgPos_eq hzR]
            have hgz_nn : 0 ≤ g z := mul_nonneg (by linarith [hz.1]) (hm_nonneg z)
            calc g z * h z ≤ g z * (S * Real.exp (4 * tailInt z)) :=
                  mul_le_mul_of_nonneg_left hhz hgz_nn
              _ = S * (g z * Real.exp (4 * tailInt z)) := by ring
          have hint_dom : IntervalIntegrable
              (fun z => S * (gPos z * Real.exp (4 * ∫ t in (1 : ℝ)..z, gPos t))) volume 1 y0 := by
            have hcont_exp : ContinuousOn (fun z => Real.exp (4 * ∫ t in (1 : ℝ)..z, gPos t)) (Set.Icc 1 R) :=
              Real.continuous_exp.comp_continuousOn ((continuousOn_primitive_Icc hR1.le hgPos_int).const_mul 4)
            exact (intervalIntegrable_on_sub (hgPos_int.mul_continuousOn hcont_exp isCompact_Icc)
              ⟨le_rfl, hR1.le⟩ hy0).const_mul S
          have hint_gh : IntervalIntegrable (fun z => g z * h z) volume 1 y0 :=
            intervalIntegrable_on_sub (hg_int.mul_continuousOn hh_cont isCompact_Icc) ⟨le_rfl, hR1.le⟩ hy0
          have hI_le : (∫ z in (1 : ℝ)..y0, g z * h z) ≤ S * (Real.exp (4 * tailInt y0) / 4) := by
            calc ∫ z in (1 : ℝ)..y0, g z * h z
                ≤ ∫ z in (1 : ℝ)..y0, S * (gPos z * Real.exp (4 * ∫ t in (1 : ℝ)..z, gPos t)) :=
                  intervalIntegral.integral_mono_on hy0.1 hint_gh hint_dom hpt
              _ = S * ((Real.exp (4 * ∫ t in (1 : ℝ)..y0, gPos t) - 1) / 4) := by
                  rw [intervalIntegral.integral_const_mul,
                    integral_mul_exp_antideriv_eq hR1.le (by norm_num) hgPos_nn hgPos_int hy0]
              _ = S * ((Real.exp (4 * tailInt y0) - 1) / 4) := by rw [hF_eq y0 hy0]
              _ ≤ S * (Real.exp (4 * tailInt y0) / 4) := by
                  gcongr; linarith
          have htail_y0_nn : 0 ≤ tailInt y0 :=
            intervalIntegral.integral_nonneg hy0.1 fun z hz => mul_nonneg (by linarith [hz.1]) (hm_nonneg z)
          have hexp_le1 : Real.exp (-(4 * tailInt y0)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; linarith
          calc S = Real.exp (-(4 * tailInt y0)) * h y0 := rfl
            _ ≤ Real.exp (-(4 * tailInt y0)) * (A0 + 2 * (S * (Real.exp (4 * tailInt y0) / 4))) :=
                mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
            _ = Real.exp (-(4 * tailInt y0)) * A0 + (1 / 2 : ℝ) * S := by
                rw [mul_add]
                congr 1
                calc Real.exp (-(4 * tailInt y0)) * (2 * (S * (Real.exp (4 * tailInt y0) / 4)))
                    = (1 / 2 : ℝ) * S * (Real.exp (-(4 * tailInt y0)) * Real.exp (4 * tailInt y0)) := by ring
                  _ = (1 / 2 : ℝ) * S := by
                      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            _ ≤ 1 * A0 + (1 / 2 : ℝ) * S := by
                have := mul_le_mul_of_nonneg_right hexp_le1 hA0_pos.le; linarith
            _ = A0 + (1 / 2 : ℝ) * S := by ring
        have hS_ub : S ≤ 2 * A0 := by linarith
        have hh_ub : ∀ z ∈ Set.Icc 1 R, h z ≤ Hbound := by
          intro z hz
          have hWz : W z ≤ 2 * A0 := le_trans (hmax hz) hS_ub
          have hmul := mul_le_mul_of_nonneg_right hWz (Real.exp_pos (4 * tailInt z)).le
          have hcancel : Real.exp (-(4 * tailInt z)) * h z * Real.exp (4 * tailInt z) = h z := by
            rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          have ht_le : tailInt z ≤ Mtail := hMtail ⟨⟨z, hz.1⟩, rfl⟩
          have hexp_le : Real.exp (4 * tailInt z) ≤ Real.exp (4 * Mtail) :=
            Real.exp_le_exp.mpr (by linarith)
          calc h z ≤ 2 * A0 * Real.exp (4 * tailInt z) := by simpa [W, hcancel] using hmul
            _ ≤ 2 * A0 * Real.exp (4 * Mtail) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
        have hmu := isSLIVP_mul_integrableOn (hm_loc 0 R) hpsi_cont.continuousOn
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_on_sub hmu ⟨le_rfl, by linarith⟩ ⟨zero_le_one, hR1.le⟩)
          (intervalIntegrable_on_sub hmu ⟨zero_le_one, hR1.le⟩ ⟨by linarith, le_rfl⟩)
        have hI1R : (∫ z in (1 : ℝ)..R, m z * D.psi z) ≤ Hbound * Mtail := by
          have h1 : (∫ z in (1 : ℝ)..R, m z * D.psi z) ≤ ∫ z in (1 : ℝ)..R, Hbound * g z := by
            refine intervalIntegral.integral_mono_on hR1.le
              (intervalIntegrable_on_sub hmu ⟨zero_le_one, hR1.le⟩ ⟨by linarith, le_rfl⟩)
              ((intervalIntegrable_on_sub hg_int ⟨le_rfl, hR1.le⟩ ⟨hR1.le, le_rfl⟩).const_mul _) fun z hz => ?_
            have hz_pos : 0 < z := by linarith [hz.1]
            have hpsi_le : D.psi z ≤ Hbound * z := by
              have := hh_ub z hz; dsimp only [h] at this; rwa [div_le_iff₀ hz_pos] at this
            calc m z * D.psi z ≤ m z * (Hbound * z) := mul_le_mul_of_nonneg_left hpsi_le (hm_nonneg z)
              _ = Hbound * g z := by dsimp only [g]; ring
          rw [intervalIntegral.integral_const_mul] at h1
          have htailR : tailInt R ≤ Mtail := hMtail ⟨⟨R, hR1.le⟩, rfl⟩
          have hHb_nn : 0 ≤ Hbound := by positivity
          exact le_trans h1 (mul_le_mul_of_nonneg_left htailR hHb_nn)
        dsimp only [SLGlobalData.psi']
        linarith
  by_cases hbdd : BddAbove (Set.range fun y : Set.Ici (0 : ℝ) => D.psi' y.val)
  · let M : ℝ := ⨆ y : Set.Ici (0 : ℝ), D.psi' y.val
    have hM_ge1 : 1 ≤ M := by
      have h0 : D.psi' 0 = 1 := by simp [SLGlobalData.psi']
      exact h0 ▸ le_ciSup hbdd ⟨0, Set.self_mem_Ici⟩
    have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_ge1
    have hpsi'_le_M : ∀ y : ℝ, 0 ≤ y → D.psi' y ≤ M := fun y hy => le_ciSup hbdd ⟨y, hy⟩
    have hpsi'_tend : Tendsto D.psi' atTop (𝓝 M) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hlt : M - ε < M := by linarith
      have hex : ∃ y : Set.Ici (0 : ℝ), M - ε < D.psi' y.val := by
        by_contra hall
        push Not at hall
        have hle : M ≤ M - ε := ciSup_le hall
        linarith
      obtain ⟨⟨y0, hy0⟩, hy0_gt⟩ := hex
      refine ⟨y0, fun y hy => ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 : D.psi' y0 ≤ D.psi' y := hpsi'_mono hy
      have h2 : D.psi' y ≤ M := hpsi'_le_M y (le_trans hy0 hy)
      constructor <;> linarith
    have hratio_tend : Tendsto (fun R : ℝ => D.psi R / R) atTop (𝓝 M) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp hpsi'_tend) (ε / 2) (by linarith)
      let R1 : ℝ := max R0 1
      have hR1_ge : R0 ≤ R1 := le_max_left _ _
      have hR1_pos : 0 < R1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hR1_gt : M - ε / 2 < D.psi' R1 := by
        have h := hR0 R1 hR1_ge
        rw [Real.dist_eq, abs_lt] at h; linarith
      let K1 : ℝ := |D.psi R1| + M * R1 + 1
      have hK1_pos : 0 < K1 := by positivity
      refine ⟨max (R1 + 1) (2 * K1 / ε + 1), fun R hR => ?_⟩
      have hR_gt1 : R1 < R := by linarith [le_trans (le_max_left _ _) hR]
      have hR_pos : 0 < R := lt_trans hR1_pos hR_gt1
      have hR_big : 2 * K1 / ε < R := by linarith [le_trans (le_max_right _ _) hR]
      have hftc := hpsi_ftc hR_gt1.le
      have hcont' : ContinuousOn D.psi' (Set.Icc R1 R) := by
        have hmu := isSLIVP_mul_integrableOn (hm_loc 0 R) hpsi_cont.continuousOn
        have hc := continuousOn_primitive_Icc hR_pos.le hmu
        exact (continuousOn_const.add (continuousOn_const.mul hc)).mono
          (Set.Icc_subset_Icc_left hR1_pos.le)
      have hlb_int : D.psi' R1 * (R - R1) ≤ ∫ t in R1..R, D.psi' t := by
        have h1 := intervalIntegral.integral_mono_on hR_gt1.le intervalIntegrable_const
          (hcont'.intervalIntegrable_of_Icc (μ := volume) hR_gt1.le) (fun t ht => hpsi'_mono ht.1)
        simpa [mul_comm] using h1
      have hub_int : (∫ t in R1..R, D.psi' t) ≤ M * (R - R1) := by
        have h1 := intervalIntegral.integral_mono_on hR_gt1.le
          (hcont'.intervalIntegrable_of_Icc (μ := volume) hR_gt1.le) intervalIntegrable_const
          (fun t ht => hpsi'_le_M t (le_trans hR1_pos.le ht.1))
        simpa [mul_comm] using h1
      have hK_div : K1 / R < ε / 2 := by
        rw [div_lt_iff₀ hR_pos]
        have h1 := (div_lt_iff₀ hε).mp hR_big
        linarith
      have hpsi_lb : M - ε < D.psi R / R := by
        have h1 : (M - ε / 2) * (R - R1) ≤ D.psi R - D.psi R1 := by nlinarith
        have h2 : M * R - (ε / 2) * R - (M - ε / 2) * R1 + D.psi R1 ≤ D.psi R := by linarith
        have h3 : -(K1) ≤ -(M - ε / 2) * R1 + D.psi R1 := by
          have : -|D.psi R1| ≤ D.psi R1 := neg_abs_le _
          have : 0 ≤ (ε / 2) * R1 := by positivity
          dsimp only [K1]; linarith
        have h4 : (M - ε / 2) * R - K1 ≤ D.psi R := by linarith
        rw [lt_div_iff₀ hR_pos]
        have h5 : K1 < (ε / 2) * R := (div_lt_iff₀ hR_pos).mp hK_div
        linarith
      have hpsi_ub : D.psi R / R < M + ε := by
        have h1 : D.psi R ≤ M * R + (D.psi R1 - M * R1) := by linarith
        have h2 : D.psi R1 - M * R1 ≤ K1 := by
          have : D.psi R1 ≤ |D.psi R1| := le_abs_self _
          have : 0 ≤ M * R1 := by positivity
          dsimp only [K1]; linarith
        rw [div_lt_iff₀ hR_pos]
        have h5 : K1 < (ε / 2) * R := (div_lt_iff₀ hR_pos).mp hK_div
        linarith
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    refine ⟨M⁻¹, inv_nonneg.mpr hM_pos.le, ?_, ?_⟩
    · have hinv := hratio_tend.inv₀ hM_pos.ne'
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R _
      simp [inv_div]
    · rw [htail_iff, ← hbdd_iff]
      exact ⟨fun h => absurd h (inv_ne_zero hM_pos.ne'), fun h => absurd hbdd h⟩
  · refine ⟨0, le_rfl, ?_, ?_⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      have hnot_ub : ¬ (∀ y : Set.Ici (0 : ℝ), D.psi' y.val ≤ 2 / ε) :=
        fun h => hbdd ⟨2 / ε, by rintro _ ⟨y, rfl⟩; exact h y⟩
      push Not at hnot_ub
      obtain ⟨⟨R0, hR0⟩, hR0_gt⟩ := hnot_ub
      refine ⟨max (2 * R0 + 1) 1, fun R hR => ?_⟩
      have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hR)
      have hR_big : 2 * R0 < R := by linarith [le_trans (le_max_left _ _) hR]
      have hftc := hpsi_ftc (by linarith : R0 ≤ R)
      have hcont' : ContinuousOn D.psi' (Set.Icc R0 R) := by
        have hmu := isSLIVP_mul_integrableOn (hm_loc 0 R) hpsi_cont.continuousOn
        have hc := continuousOn_primitive_Icc hR_pos.le hmu
        exact (continuousOn_const.add (continuousOn_const.mul hc)).mono
          (Set.Icc_subset_Icc_left hR0)
      have hlb_int : D.psi' R0 * (R - R0) ≤ ∫ t in R0..R, D.psi' t := by
        have h1 := intervalIntegral.integral_mono_on (by linarith : R0 ≤ R) intervalIntegrable_const
          (hcont'.intervalIntegrable_of_Icc (μ := volume) (by linarith : R0 ≤ R)) (fun t ht => hpsi'_mono ht.1)
        simpa [mul_comm] using h1
      have hpsi_big : (1 / ε) * R < D.psi R := by
        have hpsi0_pos : 0 < D.psi R0 := D.psi_pos R0
        have hhalf : R / 2 < R - R0 := by linarith
        have h1 : (2 / ε) * (R / 2) < D.psi' R0 * (R - R0) :=
          mul_lt_mul'' hR0_gt hhalf (by positivity) (by positivity)
        have h2 : (2 / ε) * (R / 2) = (1 / ε) * R := by ring
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hR_pos.le (D.psi_pos R).le),
        div_lt_iff₀ (D.psi_pos R)]
      have := mul_lt_mul_of_pos_left hpsi_big hε
      have heq : ε * ((1 / ε) * R) = R := by field_simp [hε.ne']
      linarith
    · rw [htail_iff, ← hbdd_iff]
      exact ⟨fun _ => hbdd, fun _ => rfl⟩
theorem exists_kotani_asymptotics {m : ℝ → ℝ}
    (hm_meas : Measurable m) (hm_pos : ∀ y, 0 < m y)
    (hm_loc : ∀ a b, IntegrableOn m (Set.Icc a b) volume) :
    ∃ (ψ φ : ℝ → ℝ) (cPlus cMinus : ℝ),
      (∀ y, 0 < ψ y) ∧ (∀ y, 0 < φ y) ∧ ψ 0 * φ 1 < ψ 1 * φ 0 ∧
      0 ≤ cPlus ∧ 0 ≤ cMinus ∧
      (cPlus = 0 ↔ (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (y * m y)) = ∞) ∧
      (cMinus = 0 ↔ (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal ((-y) * m y)) = ∞) ∧
      (∀ (x : ℝ) (pR : ℝ → ℝ → ℝ),
        (∀ᶠ R : ℝ in atTop, IsSLSolOn m (-R) R (pR R) ∧ pR R (-R) = 0 ∧ pR R R = 1) →
        Tendsto (fun R : ℝ => R * pR R x) atTop (𝓝 (cPlus * ψ x))) ∧
      (∀ (x : ℝ) (qR : ℝ → ℝ → ℝ),
        (∀ᶠ R : ℝ in atTop, IsSLSolOn m (-R) R (qR R) ∧ qR R (-R) = 1 ∧ qR R R = 0) →
        Tendsto (fun R : ℝ => R * qR R x) atTop (𝓝 (cMinus * φ x))) := by
  have hm_nn : ∀ y, 0 ≤ m y := fun y => (hm_pos y).le
  obtain ⟨D⟩ := exists_slGlobalData hm_pos hm_loc
  obtain ⟨cPlus, hcPlus_nn, hcPlus_tend, hcPlus_iff⟩ := D.exists_cPlus hm_meas hm_nn hm_loc
  let mRev : ℝ → ℝ := fun z => m (-z)
  have hmRev_meas : Measurable mRev := hm_meas.comp measurable_neg
  have hmRev_pos : ∀ y, 0 < mRev y := fun y => hm_pos (-y)
  have hmRev_nn : ∀ y, 0 ≤ mRev y := fun y => hm_nn (-y)
  have hmRev_loc : ∀ a b, IntegrableOn mRev (Set.Icc a b) volume := integrableOn_neg_loc hm_loc
  let DRev : SLGlobalData mRev := {
    f0 := fun y => D.f0 (-y)
    f1 := fun y => -(D.f1 (-y))
    hf0_cont := D.hf0_cont.comp continuous_neg
    hf1_cont := (D.hf1_cont.comp continuous_neg).neg
    hf0_eq := fun y => by
      have h := D.hf0_eq (-y)
      have hcomp : (∫ z in (0 : ℝ)..(-y), (-y - z) * m z * D.f0 z) =
          ∫ w in (0 : ℝ)..y, (y - w) * mRev w * D.f0 (-w) := by
        have h1 := intervalIntegral.integral_comp_neg (fun z => (-y - z) * m z * D.f0 z) (a := 0) (b := y)
        simp only [neg_zero] at h1
        rw [intervalIntegral.integral_symm 0 (-y)] at h1
        have h2 : (∫ w in (0 : ℝ)..y, (y - w) * mRev w * D.f0 (-w)) =
            -(∫ w in (0 : ℝ)..y, (-y - -w) * m (-w) * D.f0 (-w)) := by
          rw [← intervalIntegral.integral_neg]; congr 1; funext w; dsimp only [mRev]; ring
        linarith
      rw [hcomp] at h; linarith
    hf1_eq := fun y => by
      have h := D.hf1_eq (-y)
      have hcomp : (∫ z in (0 : ℝ)..(-y), (-y - z) * m z * D.f1 z) =
          -(∫ w in (0 : ℝ)..y, (y - w) * mRev w * -(D.f1 (-w))) := by
        have h1 := intervalIntegral.integral_comp_neg (fun z => (-y - z) * m z * D.f1 z) (a := 0) (b := y)
        simp only [neg_zero] at h1
        rw [intervalIntegral.integral_symm 0 (-y)] at h1
        have h2 : (∫ w in (0 : ℝ)..y, (y - w) * mRev w * -(D.f1 (-w))) =
            ∫ w in (0 : ℝ)..y, (-y - -w) * m (-w) * D.f1 (-w) := by
          congr 1; funext w; dsimp only [mRev]; ring
        linarith
      rw [hcomp] at h; linarith
    LPlus := -D.LMinus
    LMinus := -D.LPlus
    hLPlus_pos := neg_pos.mpr D.hLMinus_neg
    hLMinus_neg := neg_lt_zero.mpr D.hLPlus_pos
    hq_tend_top := by
      have h := (D.hq_tend_bot.comp tendsto_neg_atTop_atBot).neg
      refine h.congr fun y => by simp [neg_div]
    hq_tend_bot := by
      have h := (D.hq_tend_top.comp tendsto_neg_atBot_atTop).neg
      refine h.congr fun y => by simp [neg_div]
    hq_lt_top := fun y => by rw [neg_div]; exact neg_lt_neg (D.hbot_lt_q (-y))
    hbot_lt_q := fun y => by rw [neg_div]; exact neg_lt_neg (D.hq_lt_top (-y))
    hf0_ge_one := fun y => D.hf0_ge_one (-y)
  }
  obtain ⟨cMinus, hcMinus_nn, hcMinus_tend, hcMinus_iff⟩ := DRev.exists_cPlus hmRev_meas hmRev_nn hmRev_loc
  have hDRev_psi : ∀ y, DRev.psi y = D.phi (-y) := by
    intro y; simp [SLGlobalData.psi, SLGlobalData.phi, DRev]; ring
  have hDRev_phi : ∀ y, DRev.phi y = D.psi (-y) := by
    intro y; simp [SLGlobalData.psi, SLGlobalData.phi, DRev]; ring
  have hcMinus_tail : (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (y * mRev y)) =
      ∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal ((-y) * m y) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Iio]
    have hcomp := lintegral_neg_eq_self (μ := volume)
      (f := Set.indicator (Set.Iio (-1 : ℝ)) (fun y => ENNReal.ofReal ((-y) * m y)))
    rw [← hcomp]
    congr 1; funext y
    by_cases hy : 1 < y
    · have hy' : -y < -1 := by linarith
      simp [hy, hy', mRev]
    · have hy' : ¬ (-y < -1) := by linarith
      simp [hy, hy']
  refine ⟨D.psi, D.phi, cPlus, cMinus, D.psi_pos, D.phi_pos, D.psi_phi_indep hm_nn hm_loc,
    hcPlus_nn, hcMinus_nn, hcPlus_iff, hcMinus_tail ▸ hcMinus_iff, ?_, ?_⟩
  · intro x pR hpR_ev
    have hnum_tend : Tendsto (fun R : ℝ => D.psi x - (D.psi (-R) / D.phi (-R)) * D.phi x) atTop (𝓝 (D.psi x)) := by
      simpa using tendsto_const_nhds.sub (D.psi_ratio_bot_zero.mul_const (D.phi x))
    have hden_tend : Tendsto (fun R : ℝ => 1 - (D.psi (-R) / D.phi (-R)) * (D.phi R / D.psi R)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (D.psi_ratio_bot_zero.mul D.phi_ratio_top_zero)
    have hprod : Tendsto (fun R : ℝ => (R / D.psi R) *
        ((D.psi x - (D.psi (-R) / D.phi (-R)) * D.phi x) /
          (1 - (D.psi (-R) / D.phi (-R)) * (D.phi R / D.psi R)))) atTop (𝓝 (cPlus * D.psi x)) := by
      simpa using hcPlus_tend.mul (hnum_tend.div hden_tend one_ne_zero)
    refine hprod.congr' ?_
    filter_upwards [hpR_ev, Filter.eventually_gt_atTop (max |x| 1)] with R ⟨hsol, hL, hR1⟩ hR_big
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hR_big.le)
    have hx_mem : x ∈ Set.Icc (-R) R := abs_le.mp (le_trans (le_max_left _ _) hR_big.le)
    have hform := D.pPlus_eq_formula hm_nn hm_loc hR_pos hsol hL hR1 hx_mem
    have hpsiR_ne : D.psi R ≠ 0 := (D.psi_pos R).ne'
    rw [hform]
    field_simp [hpsiR_ne]
  · intro x qR hqR_ev
    have hR_phi : Tendsto (fun R : ℝ => R / D.phi (-R)) atTop (𝓝 cMinus) := by
      simpa [hDRev_psi] using hcMinus_tend
    have hnum_tend : Tendsto (fun R : ℝ => D.phi x - (D.phi R / D.psi R) * D.psi x) atTop (𝓝 (D.phi x)) := by
      simpa using tendsto_const_nhds.sub (D.phi_ratio_top_zero.mul_const (D.psi x))
    have hden_tend : Tendsto (fun R : ℝ => 1 - (D.phi R / D.psi R) * (D.psi (-R) / D.phi (-R))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (D.phi_ratio_top_zero.mul D.psi_ratio_bot_zero)
    have hprod : Tendsto (fun R : ℝ => (R / D.phi (-R)) *
        ((D.phi x - (D.phi R / D.psi R) * D.psi x) /
          (1 - (D.phi R / D.psi R) * (D.psi (-R) / D.phi (-R))))) atTop (𝓝 (cMinus * D.phi x)) := by
      simpa using hR_phi.mul (hnum_tend.div hden_tend one_ne_zero)
    refine hprod.congr' ?_
    filter_upwards [hqR_ev, Filter.eventually_gt_atTop (max |x| 1)] with R ⟨hsol, hL, hR1⟩ hR_big
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hR_big.le)
    have hx_mem : x ∈ Set.Icc (-R) R := abs_le.mp (le_trans (le_max_left _ _) hR_big.le)
    have hform := D.pMinus_eq_formula hm_nn hm_loc hR_pos hsol hL hR1 hx_mem
    have hphiL_ne : D.phi (-R) ≠ 0 := (D.phi_pos (-R)).ne'
    rw [hform]
    field_simp [hphiL_ne]
end
end MO228950.KotaniAsymptotics

theorem OMA.solution : OMA.R_mo_228950_R1.H1 := by
  intro m hm_meas hm_pos hm_loc
  have hm_nn : ∀ y, 0 ≤ m y := fun y => (hm_pos y).le
  obtain ⟨ψ, φ, cPlus, cMinus, hψ_pos, hφ_pos, h_indep, hcPlus_nn, hcMinus_nn,
    hcPlus_iff, hcMinus_iff, hpR_tend, hqR_tend⟩ :=
    MO228950.KotaniAsymptotics.exists_kotani_asymptotics hm_meas hm_pos hm_loc
  have hex_pq : ∀ R : ℝ, ∃ p q : ℝ → ℝ,
      0 < R → (MO228950.SturmLiouville.IsSLSolOn m (-R) R p ∧ p (-R) = 0 ∧ p R = 1 ∧ (∀ y ∈ Set.Icc (-R) R, 0 ≤ p y ∧ p y ≤ 1)) ∧
              (MO228950.SturmLiouville.IsSLSolOn m (-R) R q ∧ q (-R) = 1 ∧ q R = 0 ∧ (∀ y ∈ Set.Icc (-R) R, 0 ≤ q y ∧ q y ≤ 1)) := by
    intro R
    by_cases hR : 0 < R
    · obtain ⟨p, hp1, hp2, hp3, hp4⟩ := MO228950.SturmLiouville.exists_pPlus (by linarith : -R < R) hm_nn (hm_loc (-R) R)
      obtain ⟨q, hq1, hq2, hq3, hq4⟩ := MO228950.SturmLiouville.exists_pMinus (by linarith : -R < R) hm_nn (hm_loc (-R) R)
      exact ⟨p, q, fun _ => ⟨⟨hp1, hp2, hp3, hp4⟩, ⟨hq1, hq2, hq3, hq4⟩⟩⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hR⟩
  choose pR qR hpqR using hex_pq
  refine ⟨ψ, φ, cPlus, cMinus, pR, qR, hψ_pos, hφ_pos, h_indep, hcPlus_nn, hcMinus_nn, hcPlus_iff, hcMinus_iff, ?_, ?_⟩
  · intro R hR
    obtain ⟨⟨⟨αp, βp, hp_cont, hp_eq⟩, hp1, hp2, hp3⟩, ⟨⟨αq, βq, hq_cont, hq_eq⟩, hq1, hq2, hq3⟩⟩ := hpqR R hR
    exact ⟨⟨hp_cont, ⟨αp, βp, hp_eq⟩, hp1, hp2, hp3⟩, ⟨hq_cont, ⟨αq, βq, hq_eq⟩, hq1, hq2, hq3⟩⟩
  · intro x
    refine ⟨hpR_tend x pR (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun R hR => ?_),
      hqR_tend x qR (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun R hR => ?_)⟩
    · have h := (hpqR R hR).1; exact ⟨h.1, h.2.1, h.2.2.1⟩
    · have h := (hpqR R hR).2; exact ⟨h.1, h.2.1, h.2.2.1⟩
