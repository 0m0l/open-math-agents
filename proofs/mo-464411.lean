-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_464411
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Order.ProjIcc

namespace Mo464411Proof

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal BoundedContinuousFunction

abbrev Eigenstate := OMA.S_mo_464411.Eigenstate
abbrev BoundaryMap := OMA.S_mo_464411.BoundaryMap

private noncomputable def coeffBound (u : ℝ → ℂ) (lam : ℂ) (t : ℝ) : ℝ :=
  (2 + ‖lam‖) + 2 * ‖u t‖ ^ 2

private lemma coeffBound_nonneg (u : ℝ → ℂ) (lam : ℂ) (t : ℝ) :
    0 ≤ coeffBound u lam t := by
  unfold coeffBound
  positivity

private lemma norm_fst_le_eigenstate (v : Eigenstate) : ‖v.1‖ ≤ ‖v‖ := by
  simp [Prod.norm_def]

private lemma norm_snd_le_eigenstate (v : Eigenstate) : ‖v.2‖ ≤ ‖v‖ := by
  simp [Prod.norm_def]

private lemma exists_bound_of_eventually_le {f : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hN : ∀ n ≥ N, f n ≤ C) : ∃ B : ℝ, C ≤ B ∧ ∀ n, f n ≤ B := by
  induction N generalizing C with
  | zero => exact ⟨C, le_rfl, fun n => hN n (Nat.zero_le n)⟩
  | succ k ih =>
    obtain ⟨B, hCB, hB⟩ := ih (C := max C (f k)) (fun n hn => by
      rcases eq_or_lt_of_le hn with rfl | hlt
      · exact le_max_right _ _
      · exact (hN n hlt).trans (le_max_left _ _))
    exact ⟨B, (le_max_left C (f k)).trans hCB, hB⟩

private lemma norm_system_le (u : ℝ → ℂ) (lam : ℂ) (t : ℝ) (v : Eigenstate) :
    ‖OMA.S_mo_464411.system u lam t v‖ ≤ coeffBound u lam t * ‖v‖ := by
  rw [OMA.S_mo_464411.system, Prod.norm_def]
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le_eigenstate v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le_eigenstate v
  have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
  have hu_nn : 0 ≤ ‖u t‖ := norm_nonneg (u t)
  have hlam_nn : 0 ≤ ‖lam‖ := norm_nonneg lam
  have hu_sq : ‖u t‖ ≤ 1 + ‖u t‖ ^ 2 := by nlinarith [sq_nonneg (‖u t‖ - 1)]
  apply max_le
  · calc
      ‖u t * v.1 + v.2‖ ≤ ‖u t * v.1‖ + ‖v.2‖ := norm_add_le _ _
      _ = ‖u t‖ * ‖v.1‖ + ‖v.2‖ := by rw [norm_mul]
      _ ≤ ‖u t‖ * ‖v‖ + ‖v‖ := by nlinarith
      _ ≤ coeffBound u lam t * ‖v‖ := by
        unfold coeffBound
        nlinarith
  · calc
      ‖-(lam + u t ^ 2) * v.1 - u t * v.2‖
          ≤ ‖-(lam + u t ^ 2) * v.1‖ + ‖u t * v.2‖ := norm_sub_le _ _
      _ = ‖lam + u t ^ 2‖ * ‖v.1‖ + ‖u t‖ * ‖v.2‖ := by rw [norm_mul, norm_neg, norm_mul]
      _ ≤ (‖lam‖ + ‖u t‖ ^ 2) * ‖v‖ + ‖u t‖ * ‖v‖ := by
        have h1 : ‖lam + u t ^ 2‖ ≤ ‖lam‖ + ‖u t‖ ^ 2 := by
          calc
            ‖lam + u t ^ 2‖ ≤ ‖lam‖ + ‖u t ^ 2‖ := norm_add_le _ _
            _ = ‖lam‖ + ‖u t‖ ^ 2 := by rw [norm_pow]
        nlinarith [norm_nonneg (lam + u t ^ 2)]
      _ ≤ coeffBound u lam t * ‖v‖ := by
        unfold coeffBound
        nlinarith

private lemma system_sub (u : ℝ → ℂ) (lam : ℂ) (t : ℝ) (v w : Eigenstate) :
    OMA.S_mo_464411.system u lam t v - OMA.S_mo_464411.system u lam t w =
      OMA.S_mo_464411.system u lam t (v - w) := by
  ext <;> simp [OMA.S_mo_464411.system] <;> ring

private lemma norm_system_param_diff_le (u₁ u₂ : ℝ → ℂ) (lam₁ lam₂ : ℂ) (t : ℝ) (v : Eigenstate) :
    ‖OMA.S_mo_464411.system u₁ lam₁ t v - OMA.S_mo_464411.system u₂ lam₂ t v‖ ≤
      (‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ + ‖u₁ t - u₂ t‖ * ‖u₁ t + u₂ t‖) * ‖v‖ := by
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le_eigenstate v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le_eigenstate v
  have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
  rw [Prod.norm_def]
  apply max_le
  · have hfst :
        (OMA.S_mo_464411.system u₁ lam₁ t v - OMA.S_mo_464411.system u₂ lam₂ t v).1 =
          (u₁ t - u₂ t) * v.1 := by
      simp [OMA.S_mo_464411.system]
      ring
    rw [hfst, norm_mul]
    have hnn1 : 0 ≤ ‖lam₁ - lam₂‖ := norm_nonneg _
    have hnn2 : 0 ≤ ‖u₁ t - u₂ t‖ * ‖u₁ t + u₂ t‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (u₁ t - u₂ t)]
  · have hsnd :
        (OMA.S_mo_464411.system u₁ lam₁ t v - OMA.S_mo_464411.system u₂ lam₂ t v).2 =
          -((lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)) * v.1 - (u₁ t - u₂ t) * v.2 := by
      simp [OMA.S_mo_464411.system]
      ring
    rw [hsnd]
    calc
      ‖-((lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)) * v.1 - (u₁ t - u₂ t) * v.2‖
          ≤ ‖-((lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)) * v.1‖ + ‖(u₁ t - u₂ t) * v.2‖ :=
        norm_sub_le _ _
      _ = ‖(lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)‖ * ‖v.1‖ + ‖u₁ t - u₂ t‖ * ‖v.2‖ := by
        rw [norm_mul, norm_neg, norm_mul]
      _ ≤ (‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * ‖u₁ t + u₂ t‖) * ‖v‖ + ‖u₁ t - u₂ t‖ * ‖v‖ := by
        have h1 :
            ‖(lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)‖ ≤
              ‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * ‖u₁ t + u₂ t‖ := by
          calc
            ‖(lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)‖
                ≤ ‖lam₁ - lam₂‖ + ‖(u₁ t - u₂ t) * (u₁ t + u₂ t)‖ := norm_add_le _ _
            _ = ‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ * ‖u₁ t + u₂ t‖ := by rw [norm_mul]
        nlinarith [norm_nonneg ((lam₁ - lam₂) + (u₁ t - u₂ t) * (u₁ t + u₂ t)),
          norm_nonneg (u₁ t - u₂ t)]
      _ = (‖lam₁ - lam₂‖ + ‖u₁ t - u₂ t‖ + ‖u₁ t - u₂ t‖ * ‖u₁ t + u₂ t‖) * ‖v‖ := by ring

private lemma integral_Icc_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → E) :
    ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma integrableOn_sq_norm_of_memLp {a b : ℝ} {u : ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b))) :
    IntegrableOn (fun t => ‖u t‖ ^ 2) (Set.Icc a b) volume :=
  (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu

private lemma integrableOn_coeffBound_of_memLp {a b : ℝ} {u : ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b))) (lam : ℂ) :
    IntegrableOn (coeffBound u lam) (Set.Icc a b) volume := by
  unfold coeffBound
  have hfin : volume (Set.Icc a b) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  exact (integrableOn_const (C := 2 + ‖lam‖) hfin.ne).add
    ((integrableOn_sq_norm_of_memLp hu).const_mul 2)

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {a b x y : ℝ} {f : ℝ → E}
    (hf : IntegrableOn f (Set.Icc a b) volume)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    IntervalIntegrable f volume x y :=
  (hf.mono_set (Set.uIcc_subset_Icc hx hy)).intervalIntegrable

private lemma integrableOn_system_of_memLp {a b : ℝ} {u : ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b))) (lam : ℂ)
    {v : ℝ → Eigenstate} (hv : ContinuousOn v (Set.Icc a b)) :
    IntegrableOn (fun t => OMA.S_mo_464411.system u lam t (v t)) (Set.Icc a b) volume := by
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Icc a b)) :=
    hv.aestronglyMeasurable measurableSet_Icc
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)) := hu.aestronglyMeasurable
  have hv1_meas : AEStronglyMeasurable (fun t => (v t).1) (volume.restrict (Set.Icc a b)) :=
    continuous_fst.comp_aestronglyMeasurable hv_meas
  have hv2_meas : AEStronglyMeasurable (fun t => (v t).2) (volume.restrict (Set.Icc a b)) :=
    continuous_snd.comp_aestronglyMeasurable hv_meas
  have hsys_meas :
      AEStronglyMeasurable (fun t => OMA.S_mo_464411.system u lam t (v t))
        (volume.restrict (Set.Icc a b)) := by
    unfold OMA.S_mo_464411.system
    apply AEStronglyMeasurable.prodMk
    · exact (hu_meas.mul hv1_meas).add hv2_meas
    · have hu2 : AEStronglyMeasurable (fun t => u t ^ 2) (volume.restrict (Set.Icc a b)) :=
        (hu_meas.mul hu_meas).congr (Eventually.of_forall fun t => (pow_two (u t)).symm)
      have h1 :
          AEStronglyMeasurable (fun t => -(lam + u t ^ 2) * (v t).1)
            (volume.restrict (Set.Icc a b)) :=
        ((aestronglyMeasurable_const.add hu2).neg).mul hv1_meas
      exact h1.sub (hu_meas.mul hv2_meas)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hdom : Integrable (fun t => coeffBound u lam t * M) (volume.restrict (Set.Icc a b)) :=
    (integrableOn_coeffBound_of_memLp hu lam).mul_const M
  refine hdom.mono' hsys_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (norm_system_le u lam t (v t)).trans
    (mul_le_mul_of_nonneg_left (hM t ht) (coeffBound_nonneg u lam t))

private lemma integral_sq_norm_eq_toReal_eLpNorm_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Set.Icc a b))) :
    ∫ t in a..b, ‖f t‖ ^ 2 = (eLpNorm f 2 (volume.restrict (Set.Icc a b))).toReal ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  rw [← integral_Icc_eq_intervalIntegral hab]
  have hmeas : AEStronglyMeasurable (fun t => ‖f t‖ ^ 2) μ :=
    (integrableOn_sq_norm_of_memLp hf).aestronglyMeasurable
  have hnonneg : 0 ≤ᵐ[μ] fun t => ‖f t‖ ^ 2 := Eventually.of_forall fun t => sq_nonneg _
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
  have hcongr :
      (∫⁻ t, ENNReal.ofReal (‖f t‖ ^ 2) ∂μ) = ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μ := by
    refine lintegral_congr fun t => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  rw [hcongr]
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h2toReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [MeasureTheory.lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)]
  have heq : eLpNorm' f 2 μ = eLpNorm f 2 μ := by
    rw [MeasureTheory.eLpNorm_eq_eLpNorm' h2 h2top, h2toReal]
  rw [heq, ENNReal.rpow_two, ENNReal.toReal_pow]

private lemma tendsto_integral_sq_norm_sub {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℂ} {U : ℕ → ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b)))
    (hU : ∀ n, MemLp (U n) 2 (volume.restrict (Set.Icc a b)))
    (hconv : Tendsto (fun n => eLpNorm (U n - u) 2 (volume.restrict (Set.Icc a b))) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in a..b, ‖U n t - u t‖ ^ 2) atTop (𝓝 0) := by
  have heq :
      (fun n => ∫ t in a..b, ‖U n t - u t‖ ^ 2) =
        fun n => (eLpNorm (U n - u) 2 (volume.restrict (Set.Icc a b))).toReal ^ 2 := by
    funext n
    simpa [Pi.sub_apply] using integral_sq_norm_eq_toReal_eLpNorm_sq hab ((hU n).sub hu)
  rw [heq]
  have htoReal :
      Tendsto (fun n => (eLpNorm (U n - u) 2 (volume.restrict (Set.Icc a b))).toReal)
        atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hconv
  simpa using htoReal.pow 2

private lemma volterra_step_bound {a b c d : ℝ} {g : ℝ → ℝ} {v : ℝ → Eigenstate}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b)
    (hv : ContinuousOn v (Set.Icc a b))
    (hg_nn : ∀ t, 0 ≤ g t)
    (hg_int : IntegrableOn g (Set.Icc a b) volume)
    (hg_half : ∫ t in c..d, g t ≤ 1 / 2)
    (hstep : ∀ x ∈ Set.Icc c d, ‖v x - v c‖ ≤ ∫ t in c..x, g t * ‖v t‖) :
    ∀ x ∈ Set.Icc c d, ‖v x‖ ≤ 2 * ‖v c‖ := by
  have hv_cd : ContinuousOn v (Set.Icc c d) := hv.mono (Set.Icc_subset_Icc hac hdb)
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hcd) hv_cd.norm
  set M : ℝ := ‖v x₀‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hleM : ∀ t ∈ Set.Icc c d, ‖v t‖ ≤ M := fun t ht => hx₀_max ht
  have hsub_x₀ : ‖v x₀ - v c‖ ≤ ∫ t in c..x₀, g t * ‖v t‖ := hstep x₀ hx₀_mem
  have hint_gv : IntegrableOn (fun t => g t * ‖v t‖) (Set.Icc a b) volume := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    have hmeas : AEStronglyMeasurable (fun t => g t * ‖v t‖) (volume.restrict (Set.Icc a b)) :=
      hg_int.aestronglyMeasurable.mul (hv.norm.aestronglyMeasurable measurableSet_Icc)
    refine (hg_int.mul_const B).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (hg_nn t) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hB t ht) (hg_nn t)
  have hc_mem : c ∈ Set.Icc a b := ⟨hac, hcd.trans hdb⟩
  have hx₀_ab : x₀ ∈ Set.Icc a b := ⟨hac.trans hx₀_mem.1, hx₀_mem.2.trans hdb⟩
  have hd_mem : d ∈ Set.Icc a b := ⟨hac.trans hcd, hdb⟩
  have hmono1 : ∫ t in c..x₀, g t * ‖v t‖ ≤ ∫ t in c..x₀, g t * M := by
    refine intervalIntegral.integral_mono_on hx₀_mem.1
      (intervalIntegrable_of_integrableOn_Icc hint_gv hc_mem hx₀_ab)
      ((intervalIntegrable_of_integrableOn_Icc hg_int hc_mem hx₀_ab).mul_const M) ?_
    intro t ht
    exact mul_le_mul_of_nonneg_left (hleM t ⟨ht.1, ht.2.trans hx₀_mem.2⟩) (hg_nn t)
  have hmono2 : ∫ t in c..x₀, g t ≤ ∫ t in c..d, g t := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc hg_int hc_mem hx₀_ab)
      (intervalIntegrable_of_integrableOn_Icc hg_int hx₀_ab hd_mem)
    have hrest : 0 ≤ ∫ t in x₀..d, g t :=
      intervalIntegral.integral_nonneg hx₀_mem.2 fun t _ => hg_nn t
    linarith
  have hM_bound : M ≤ ‖v c‖ + (1 / 2) * M := by
    calc
      M = ‖v x₀‖ := rfl
      _ ≤ ‖v c‖ + ‖v x₀ - v c‖ := by
        simpa [add_comm] using norm_le_insert' (v x₀) (v c)
      _ ≤ ‖v c‖ + ∫ t in c..x₀, g t * ‖v t‖ := by linarith
      _ ≤ ‖v c‖ + ∫ t in c..x₀, g t * M := by linarith
      _ = ‖v c‖ + (∫ t in c..x₀, g t) * M := by rw [intervalIntegral.integral_mul_const]
      _ ≤ ‖v c‖ + (∫ t in c..d, g t) * M := by
        have := mul_le_mul_of_nonneg_right hmono2 hM_nn
        linarith
      _ ≤ ‖v c‖ + (1 / 2) * M := by
        have := mul_le_mul_of_nonneg_right hg_half hM_nn
        linarith
  have hM_le : M ≤ 2 * ‖v c‖ := by linarith
  intro x hx
  exact (hleM x hx).trans hM_le

private lemma volterra_global_bound {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} {v : ℝ → Eigenstate}
    (hv : ContinuousOn v (Set.Icc a b))
    (hg_nn : ∀ t, 0 ≤ g t)
    (hg_int : IntegrableOn g (Set.Icc a b) volume)
    {N : ℕ} (hN : 0 < N)
    (hstep_int :
      ∀ k < N, ∫ t in (a + (k : ℝ) * ((b - a) / N))..(a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N)),
        g t ≤ 1 / 2)
    (hstep : ∀ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc c b, ‖v x - v c‖ ≤ ∫ t in c..x, g t * ‖v t‖) :
    ∀ x ∈ Set.Icc a b, ‖v x‖ ≤ (2 : ℝ) ^ N * ‖v a‖ := by
  set h : ℝ := (b - a) / N
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg N)
  have hgrid_le : ∀ k ≤ N, a + (k : ℝ) * h ≤ b := by
    intro k hk
    have hk' : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    calc
      a + (k : ℝ) * h ≤ a + (N : ℝ) * ((b - a) / N) := by
        have := mul_le_mul_of_nonneg_right hk' hh_nn
        linarith
      _ = b := by
        field_simp [hN_pos.ne']
        ring
  have hind :
      ∀ k ≤ N, ∀ x ∈ Set.Icc a (a + (k : ℝ) * h), ‖v x‖ ≤ (2 : ℝ) ^ k * ‖v a‖ := by
    intro k
    induction k with
    | zero =>
      intro _ x hx
      have hxa : x = a := le_antisymm (by simpa using hx.2) hx.1
      simp [hxa]
    | succ k ih =>
      intro hk x hx
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have ih' := ih (Nat.le_of_lt hk_lt)
      set c : ℝ := a + (k : ℝ) * h
      set d : ℝ := a + ((k + 1 : ℕ) : ℝ) * h
      have hac : a ≤ c := by
        have : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hh_nn
        linarith
      have hcd : c ≤ d := by
        have : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
          push_cast
          nlinarith
        linarith
      have hdb : d ≤ b := hgrid_le (k + 1) hk
      by_cases hxc : x ≤ c
      · calc
          ‖v x‖ ≤ (2 : ℝ) ^ k * ‖v a‖ := ih' x ⟨hx.1, hxc⟩
          _ ≤ (2 : ℝ) ^ (k + 1) * ‖v a‖ := by
            have h2k : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
            have hva : 0 ≤ ‖v a‖ := norm_nonneg _
            rw [pow_succ]
            nlinarith
      · push Not at hxc
        have hvc : ‖v c‖ ≤ (2 : ℝ) ^ k * ‖v a‖ := ih' c ⟨hac, le_rfl⟩
        have hcd_bound : ∀ y ∈ Set.Icc c d, ‖v y‖ ≤ 2 * ‖v c‖ := by
          refine volterra_step_bound hac hcd hdb hv hg_nn hg_int (hstep_int k hk_lt) ?_
          intro y hy
          exact hstep c ⟨hac, hcd.trans hdb⟩ y ⟨hy.1, hy.2.trans hdb⟩
        calc
          ‖v x‖ ≤ 2 * ‖v c‖ := hcd_bound x ⟨hxc.le, hx.2⟩
          _ ≤ 2 * ((2 : ℝ) ^ k * ‖v a‖) := by linarith
          _ = (2 : ℝ) ^ (k + 1) * ‖v a‖ := by ring
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlast : a + (N : ℝ) * h = b := by
    simp only [h]
    field_simp [hN_pos.ne']
    ring
  intro x hx
  exact hind N le_rfl x (by simpa [hlast] using hx)

private lemma exists_delta_integral_lt {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Icc a b) volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |x - y| < δ → |∫ t in x..y, g t| < ε := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hcont : ContinuousOn (fun x => ∫ t in a..x, g t) (Set.Icc a b) := by
    have := intervalIntegral.continuousOn_primitive_interval (huIcc.symm ▸ hg_int)
    simpa [huIcc] using this
  have huc : UniformContinuousOn (fun x => ∫ t in a..x, g t) (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hdist : dist y x < δ := by
    rw [Real.dist_eq, abs_sub_comm]
    exact hxy
  have hF := hδ_spec y hy x hx hdist
  rw [Real.dist_eq] at hF
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc hg_int (Set.left_mem_Icc.mpr hab) hx)
    (intervalIntegrable_of_integrableOn_Icc hg_int hx hy)
  have heq : ∫ t in x..y, g t = (∫ t in a..y, g t) - ∫ t in a..x, g t := by linarith
  rw [heq]
  exact hF

private lemma exists_delta_fin_integral_lt {a b : ℝ} (hab : a ≤ b) (G : ℕ → ℝ → ℝ)
    (hG : ∀ n, IntegrableOn (G n) (Set.Icc a b) volume) {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ δ > 0, ∀ n < N₀, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |x - y| < δ → |∫ t in x..y, G n t| < ε := by
  induction N₀ with
  | zero =>
    exact ⟨1, zero_lt_one, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ m ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    obtain ⟨δ₂, hδ₂, h₂⟩ := exists_delta_integral_lt hab (hG m) hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun n hn x hx y hy hxy => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact h₁ n hlt x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))
    · exact h₂ x hx y hy (lt_of_lt_of_le hxy (min_le_right _ _))

private lemma volterra_step_of_integral_eq {a b : ℝ} {u : ℝ → ℂ} {lam : ℂ} {v : ℝ → Eigenstate}
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b)))
    (hv : ContinuousOn v (Set.Icc a b))
    (heq : ∀ x ∈ Set.Icc a b, v x = v a + ∫ t in a..x, OMA.S_mo_464411.system u lam t (v t)) :
    ∀ c ∈ Set.Icc a b, ∀ x ∈ Set.Icc c b,
      ‖v x - v c‖ ≤ ∫ t in c..x, coeffBound u lam t * ‖v t‖ := by
  have hint_sys := integrableOn_system_of_memLp hu lam hv
  have hint_rhs : IntegrableOn (fun t => coeffBound u lam t * ‖v t‖) (Set.Icc a b) volume := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
    have hcg := integrableOn_coeffBound_of_memLp hu lam
    have hmeas :
        AEStronglyMeasurable (fun t => coeffBound u lam t * ‖v t‖)
          (volume.restrict (Set.Icc a b)) :=
      hcg.aestronglyMeasurable.mul (hv.norm.aestronglyMeasurable measurableSet_Icc)
    refine (hcg.mul_const B).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (coeffBound_nonneg u lam t) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hB t ht) (coeffBound_nonneg u lam t)
  intro c hc x hx
  have hx_ab : x ∈ Set.Icc a b := ⟨hc.1.trans hx.1, hx.2⟩
  have ha_ab : a ∈ Set.Icc a b := ⟨le_rfl, hc.1.trans hc.2⟩
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_integrableOn_Icc hint_sys ha_ab hc)
    (intervalIntegrable_of_integrableOn_Icc hint_sys hc hx_ab)
  have hdiff : v x - v c = ∫ t in c..x, OMA.S_mo_464411.system u lam t (v t) := by
    rw [heq x hx_ab, heq c hc]
    rw [← hadj]
    abel
  rw [hdiff]
  calc
    ‖∫ t in c..x, OMA.S_mo_464411.system u lam t (v t)‖
        ≤ ∫ t in c..x, ‖OMA.S_mo_464411.system u lam t (v t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hx.1
    _ ≤ ∫ t in c..x, coeffBound u lam t * ‖v t‖ := by
      refine intervalIntegral.integral_mono_on hx.1
        (intervalIntegrable_of_integrableOn_Icc hint_sys.norm hc hx_ab)
        (intervalIntegrable_of_integrableOn_Icc hint_rhs hc hx_ab) ?_
      intro t _
      exact norm_system_le u lam t (v t)

private lemma volterra_unique {a b : ℝ} (hab : a ≤ b) {u : ℝ → ℂ} {lam : ℂ}
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b)))
    {v₁ v₂ : ℝ → Eigenstate}
    (hv₁ : ContinuousOn v₁ (Set.Icc a b)) (hv₂ : ContinuousOn v₂ (Set.Icc a b))
    (hinit : v₁ a = v₂ a)
    (heq₁ : ∀ x ∈ Set.Icc a b, v₁ x = v₁ a + ∫ t in a..x, OMA.S_mo_464411.system u lam t (v₁ t))
    (heq₂ : ∀ x ∈ Set.Icc a b, v₂ x = v₂ a + ∫ t in a..x, OMA.S_mo_464411.system u lam t (v₂ t)) :
    ∀ x ∈ Set.Icc a b, v₁ x = v₂ x := by
  let w : ℝ → Eigenstate := fun x => v₁ x - v₂ x
  have hw_cont : ContinuousOn w (Set.Icc a b) := hv₁.sub hv₂
  have hw_a : w a = 0 := sub_eq_zero.mpr hinit
  have hint₁ := integrableOn_system_of_memLp hu lam hv₁
  have hint₂ := integrableOn_system_of_memLp hu lam hv₂
  have hw_eq :
      ∀ x ∈ Set.Icc a b, w x = w a + ∫ t in a..x, OMA.S_mo_464411.system u lam t (w t) := by
    intro x hx
    have ha_ab : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hsub :
        (∫ t in a..x, OMA.S_mo_464411.system u lam t (v₁ t)) -
          (∫ t in a..x, OMA.S_mo_464411.system u lam t (v₂ t)) =
          ∫ t in a..x, OMA.S_mo_464411.system u lam t (w t) := by
      rw [← intervalIntegral.integral_sub
        (intervalIntegrable_of_integrableOn_Icc hint₁ ha_ab hx)
        (intervalIntegrable_of_integrableOn_Icc hint₂ ha_ab hx)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      exact system_sub u lam t (v₁ t) (v₂ t)
    dsimp only [w]
    rw [heq₁ x hx, heq₂ x hx, hinit, sub_self, zero_add]
    calc
      (v₂ a + ∫ t in a..x, OMA.S_mo_464411.system u lam t (v₁ t)) -
          (v₂ a + ∫ t in a..x, OMA.S_mo_464411.system u lam t (v₂ t))
          = (∫ t in a..x, OMA.S_mo_464411.system u lam t (v₁ t)) -
              (∫ t in a..x, OMA.S_mo_464411.system u lam t (v₂ t)) := by abel
      _ = ∫ t in a..x, OMA.S_mo_464411.system u lam t (v₁ t - v₂ t) := hsub
  have hg_int := integrableOn_coeffBound_of_memLp hu lam
  obtain ⟨δ, hδ, hδ_spec⟩ := exists_delta_integral_lt hab hg_int (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hN_pos : 0 < N := by
    have hnn : 0 ≤ (b - a) / δ := div_nonneg (sub_nonneg.mpr hab) hδ.le
    exact Nat.cast_pos.mp (lt_of_le_of_lt hnn hN_gt)
  have hstep_len : (b - a) / N < δ := by
    have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN_pos']
    have := (div_lt_iff₀ hδ).mp hN_gt
    linarith
  have hstep_int :
      ∀ k < N, ∫ t in (a + (k : ℝ) * ((b - a) / N))..(a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N)),
        coeffBound u lam t ≤ 1 / 2 := by
    intro k hk
    have hN_pos' : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hnn : 0 ≤ (b - a) / N := div_nonneg (sub_nonneg.mpr hab) hN_pos'.le
    have hxk_mem : a + (k : ℝ) * ((b - a) / N) ∈ Set.Icc a b := by
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
      have hk' : (k : ℝ) ≤ N := Nat.cast_le.mpr (Nat.le_of_lt hk)
      calc
        a + (k : ℝ) * ((b - a) / N) ≤ a + (N : ℝ) * ((b - a) / N) := by nlinarith
        _ = b := by field_simp [hN_pos'.ne']; ring
    have hxk1_mem : a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N) ∈ Set.Icc a b := by
      refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)], ?_⟩
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
      calc
        a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N) ≤ a + (N : ℝ) * ((b - a) / N) := by nlinarith
        _ = b := by field_simp [hN_pos'.ne']; ring
    have hdiff_abs :
        |(a + (k : ℝ) * ((b - a) / N)) - (a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N))| < δ := by
      have : (a + (k : ℝ) * ((b - a) / N)) - (a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N)) =
          -((b - a) / N) := by push_cast; ring
      rw [this, abs_neg, abs_of_nonneg hnn]
      exact hstep_len
    exact (le_abs_self _).trans (hδ_spec _ hxk_mem _ hxk1_mem hdiff_abs).le
  have hbound := volterra_global_bound hab hw_cont (coeffBound_nonneg u lam) hg_int hN_pos hstep_int
    (volterra_step_of_integral_eq hu hw_cont hw_eq)
  intro x hx
  have hwx : ‖w x‖ ≤ 0 := by simpa [hw_a] using hbound x hx
  have hzero : w x = 0 := norm_le_zero_iff.mp hwx
  exact sub_eq_zero.mp hzero

private lemma coeffBound_le_dom {u : ℝ → ℂ} {U : ℝ → ℂ} {lam : ℂ} {L : ℝ} (hL : ‖lam‖ ≤ L)
    (t : ℝ) :
    coeffBound U lam t ≤ ((2 + L) + 4 * ‖u t‖ ^ 2) + 4 * ‖U t - u t‖ ^ 2 := by
  unfold coeffBound
  have htri : ‖U t‖ ≤ ‖u t‖ + ‖U t - u t‖ := by
    have : U t = u t + (U t - u t) := by abel
    calc
      ‖U t‖ = ‖u t + (U t - u t)‖ := by rw [← this]
      _ ≤ ‖u t‖ + ‖U t - u t‖ := norm_add_le _ _
  have hsq : ‖U t‖ ^ 2 ≤ 2 * ‖u t‖ ^ 2 + 2 * ‖U t - u t‖ ^ 2 := by
    nlinarith [sq_nonneg (‖u t‖ - ‖U t - u t‖), norm_nonneg (U t), norm_nonneg (u t),
      norm_nonneg (U t - u t)]
  linarith

private lemma integral_coeffBound_le {a b x y : ℝ} (hab : a ≤ b)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y)
    {u U : ℝ → ℂ} {lam : ℂ} {L : ℝ} (hL : ‖lam‖ ≤ L)
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b)))
    (hU : MemLp U 2 (volume.restrict (Set.Icc a b))) :
    ∫ t in x..y, coeffBound U lam t ≤
      (∫ t in x..y, ((2 + L) + 4 * ‖u t‖ ^ 2)) + 4 * ∫ t in a..b, ‖U t - u t‖ ^ 2 := by
  have hfin : volume (Set.Icc a b) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hh_int : IntegrableOn (fun t => (2 + L) + 4 * ‖u t‖ ^ 2) (Set.Icc a b) volume :=
    (integrableOn_const hfin.ne).add ((integrableOn_sq_norm_of_memLp hu).const_mul 4)
  have hdiff_int : IntegrableOn (fun t => ‖U t - u t‖ ^ 2) (Set.Icc a b) volume := by
    simpa [Pi.sub_apply] using integrableOn_sq_norm_of_memLp (hU.sub hu)
  have hdiff4_int : IntegrableOn (fun t => 4 * ‖U t - u t‖ ^ 2) (Set.Icc a b) volume :=
    hdiff_int.const_mul 4
  have hstep1 :
      ∫ t in x..y, coeffBound U lam t ≤
        ∫ t in x..y, (((2 + L) + 4 * ‖u t‖ ^ 2) + 4 * ‖U t - u t‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hxy
      (intervalIntegrable_of_integrableOn_Icc (integrableOn_coeffBound_of_memLp hU lam) hx hy)
      (intervalIntegrable_of_integrableOn_Icc (hh_int.add hdiff4_int) hx hy) ?_
    intro t _
    exact coeffBound_le_dom hL t
  have hadd :
      ∫ t in x..y, (((2 + L) + 4 * ‖u t‖ ^ 2) + 4 * ‖U t - u t‖ ^ 2) =
        (∫ t in x..y, ((2 + L) + 4 * ‖u t‖ ^ 2)) + ∫ t in x..y, 4 * ‖U t - u t‖ ^ 2 :=
    intervalIntegral.integral_add
      (intervalIntegrable_of_integrableOn_Icc hh_int hx hy)
      (intervalIntegrable_of_integrableOn_Icc hdiff4_int hx hy)
  have hsub_le : ∫ t in x..y, ‖U t - u t‖ ^ 2 ≤ ∫ t in a..b, ‖U t - u t‖ ^ 2 := by
    have ha_ab : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
    have hb_ab : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc hdiff_int ha_ab hx)
      (intervalIntegrable_of_integrableOn_Icc hdiff_int hx hy)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_integrableOn_Icc hdiff_int ha_ab hy)
      (intervalIntegrable_of_integrableOn_Icc hdiff_int hy hb_ab)
    have hnn1 : 0 ≤ ∫ t in a..x, ‖U t - u t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hx.1 fun t _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ t in y..b, ‖U t - u t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hy.2 fun t _ => sq_nonneg _
    linarith
  rw [hadd, intervalIntegral.integral_const_mul] at hstep1
  linarith

private lemma exists_uniform_bound_and_equicontinuous
    {a b : ℝ} (hab : a < b) {B : BoundaryMap} {u : ℝ → ℂ} {U : ℕ → ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b)))
    (hU : ∀ n, MemLp (U n) 2 (volume.restrict (Set.Icc a b)))
    (hU_conv : Tendsto (fun n => eLpNorm (U n - u) 2 (volume.restrict (Set.Icc a b))) atTop (𝓝 0))
    {eigenvalue : ℂ} {Λ : ℕ → ℂ} (hΛ : Tendsto Λ atTop (𝓝 eigenvalue))
    {V : ℕ → ℝ → Eigenstate}
    (hV : ∀ n, OMA.S_mo_464411.IsNormalizedEigenstate a b B (U n) (Λ n) (V n)) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ x ∈ Set.Icc a b, ‖V n x‖ ≤ M) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |x - y| < δ → ‖V n x - V n y‖ < ε) := by
  have hab_le : a ≤ b := hab.le
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ n, ‖Λ n‖ ≤ L := by
    obtain ⟨C, hC⟩ := (hΛ.norm).isBoundedUnder_le
    rw [eventually_map, eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    obtain ⟨L, _, hL⟩ := exists_bound_of_eventually_le hN
    exact ⟨L, hL⟩
  have hfin : volume (Set.Icc a b) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hh_int : IntegrableOn (fun t => (2 + L) + 4 * ‖u t‖ ^ 2) (Set.Icc a b) volume :=
    (integrableOn_const hfin.ne).add ((integrableOn_sq_norm_of_memLp hu).const_mul 4)
  have hsq_conv := tendsto_integral_sq_norm_sub hab_le hu hU hU_conv
  -- Part 1: Uniform bound
  have hbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ x ∈ Set.Icc a b, ‖V n x‖ ≤ M := by
    obtain ⟨δ, hδ, hδ_spec⟩ :=
      exists_delta_integral_lt hab_le hh_int (by norm_num : (0 : ℝ) < 1 / 4)
    obtain ⟨Ng, hNg_gt⟩ := exists_nat_gt ((b - a) / δ)
    have hNg_pos : 0 < Ng := by
      have hnn : 0 ≤ (b - a) / δ := div_nonneg (sub_nonneg.mpr hab_le) hδ.le
      exact Nat.cast_pos.mp (lt_of_le_of_lt hnn hNg_gt)
    have hstep_len : (b - a) / Ng < δ := by
      have hNg_pos' : (0 : ℝ) < Ng := Nat.cast_pos.mpr hNg_pos
      rw [div_lt_iff₀ hNg_pos']
      have := (div_lt_iff₀ hδ).mp hNg_gt
      linarith
    have htail : ∀ᶠ n in atTop, ∫ t in a..b, ‖U n t - u t‖ ^ 2 < 1 / 16 :=
      hsq_conv.eventually (gt_mem_nhds (by norm_num))
    rw [eventually_atTop] at htail
    obtain ⟨N₀, hN₀⟩ := htail
    have htail_bound : ∀ n ≥ N₀, ∀ x ∈ Set.Icc a b, ‖V n x‖ ≤ (2 : ℝ) ^ Ng := by
      intro n hn
      have hVn := hV n
      have hstep_int :
          ∀ k < Ng,
            ∫ t in (a + (k : ℝ) * ((b - a) / Ng))..(a + ((k + 1 : ℕ) : ℝ) * ((b - a) / Ng)),
              coeffBound (U n) (Λ n) t ≤ 1 / 2 := by
        intro k hk
        have hNg_pos' : (0 : ℝ) < Ng := Nat.cast_pos.mpr hNg_pos
        have hnn : 0 ≤ (b - a) / Ng := div_nonneg (sub_nonneg.mpr hab_le) hNg_pos'.le
        set xk : ℝ := a + (k : ℝ) * ((b - a) / Ng)
        set xk1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * ((b - a) / Ng)
        have hxk_le : xk ≤ xk1 := by
          dsimp only [xk, xk1]
          push_cast
          nlinarith
        have hxk_mem : xk ∈ Set.Icc a b := by
          refine ⟨by dsimp only [xk]; nlinarith [Nat.cast_nonneg (α := ℝ) k], ?_⟩
          have hk' : (k : ℝ) ≤ Ng := Nat.cast_le.mpr (Nat.le_of_lt hk)
          calc
            xk ≤ a + (Ng : ℝ) * ((b - a) / Ng) := by dsimp only [xk]; nlinarith
            _ = b := by field_simp [hNg_pos'.ne']; ring
        have hxk1_mem : xk1 ∈ Set.Icc a b := by
          refine ⟨by dsimp only [xk1]; nlinarith [Nat.cast_nonneg (α := ℝ) (k + 1)], ?_⟩
          have hk' : ((k + 1 : ℕ) : ℝ) ≤ Ng := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
          calc
            xk1 ≤ a + (Ng : ℝ) * ((b - a) / Ng) := by dsimp only [xk1]; nlinarith
            _ = b := by field_simp [hNg_pos'.ne']; ring
        have hdiff_abs : |xk - xk1| < δ := by
          have : xk - xk1 = -((b - a) / Ng) := by dsimp only [xk, xk1]; push_cast; ring
          rw [this, abs_neg, abs_of_nonneg hnn]
          exact hstep_len
        have h1 := integral_coeffBound_le hab_le hxk_mem hxk1_mem hxk_le (hL n) hu (hU n)
        have h2 : ∫ t in xk..xk1, ((2 + L) + 4 * ‖u t‖ ^ 2) < 1 / 4 :=
          lt_of_le_of_lt (le_abs_self _) (hδ_spec xk hxk_mem xk1 hxk1_mem hdiff_abs)
        have h3 : ∫ t in a..b, ‖U n t - u t‖ ^ 2 < 1 / 16 := hN₀ n hn
        linarith
      have hgb := volterra_global_bound hab_le hVn.1 (coeffBound_nonneg (U n) (Λ n))
        (integrableOn_coeffBound_of_memLp (hU n) (Λ n)) hNg_pos hstep_int
        (volterra_step_of_integral_eq (hU n) hVn.1 hVn.2.2.2)
      intro x hx
      simpa [hVn.2.1] using hgb x hx
    have hfin_bound : ∀ n, ∃ Bn : ℝ, ∀ x ∈ Set.Icc a b, ‖V n x‖ ≤ Bn := fun n =>
      isCompact_Icc.exists_bound_of_continuousOn (hV n).1
    choose Bn hBn using hfin_bound
    let fB : ℕ → ℝ := fun n => if n ≥ N₀ then (2 : ℝ) ^ Ng else Bn n
    obtain ⟨M, hM_ge, hM⟩ := exists_bound_of_eventually_le (f := fB) (C := (2 : ℝ) ^ Ng) (N := N₀)
      (fun n hn => by simp [fB, hn])
    refine ⟨M, le_trans (by positivity) hM_ge, fun n x hx => ?_⟩
    by_cases hn : n ≥ N₀
    · exact (htail_bound n hn x hx).trans hM_ge
    · have hfn : fB n = Bn n := by simp [fB, hn]
      exact (hBn n x hx).trans (hfn ▸ hM n)
  refine ⟨hbound, ?_⟩
  -- Part 2: Uniform equicontinuity
  obtain ⟨M, hM_nn, hM⟩ := hbound
  intro ε hε
  set ε' : ℝ := ε / (M + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have htail : ∀ᶠ n in atTop, ∫ t in a..b, ‖U n t - u t‖ ^ 2 < ε' / 8 :=
    hsq_conv.eventually (gt_mem_nhds (by positivity))
  rw [eventually_atTop] at htail
  obtain ⟨N₀, hN₀⟩ := htail
  obtain ⟨δ_h, hδ_h, hδ_h_spec⟩ := exists_delta_integral_lt hab_le hh_int (half_pos hε')
  obtain ⟨δ_f, hδ_f, hδ_f_spec⟩ :=
    exists_delta_fin_integral_lt hab_le (fun n => coeffBound (U n) (Λ n))
      (fun n => integrableOn_coeffBound_of_memLp (hU n) (Λ n)) hε' N₀
  refine ⟨min δ_h δ_f, lt_min hδ_h hδ_f, fun n x hx y hy hxy => ?_⟩
  have haux : ∀ p ∈ Set.Icc a b, ∀ q ∈ Set.Icc a b, p ≤ q → |p - q| < min δ_h δ_f →
      ‖V n q - V n p‖ < ε := by
    intro p hp q hq hpq hpq_abs
    have hVn := hV n
    have hstep := volterra_step_of_integral_eq (hU n) hVn.1 hVn.2.2.2 p hp q ⟨hpq, hq.2⟩
    have hint_cg := integrableOn_coeffBound_of_memLp (hU n) (Λ n)
    have hint_gv : IntegrableOn (fun t => coeffBound (U n) (Λ n) t * ‖V n t‖) (Set.Icc a b) volume := by
      have hmeas :
          AEStronglyMeasurable (fun t => coeffBound (U n) (Λ n) t * ‖V n t‖)
            (volume.restrict (Set.Icc a b)) :=
        hint_cg.aestronglyMeasurable.mul (hVn.1.norm.aestronglyMeasurable measurableSet_Icc)
      refine (hint_cg.mul_const M).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (coeffBound_nonneg _ _ t) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hM n t ht) (coeffBound_nonneg _ _ t)
    have hint_le : ∫ t in p..q, coeffBound (U n) (Λ n) t * ‖V n t‖ ≤
        (∫ t in p..q, coeffBound (U n) (Λ n) t) * M := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on hpq
        (intervalIntegrable_of_integrableOn_Icc hint_gv hp hq)
        ((intervalIntegrable_of_integrableOn_Icc hint_cg hp hq).mul_const M) ?_
      intro t ht
      exact mul_le_mul_of_nonneg_left (hM n t ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩)
        (coeffBound_nonneg _ _ t)
    have hcg_lt : ∫ t in p..q, coeffBound (U n) (Λ n) t < ε' := by
      by_cases hn : n < N₀
      · exact lt_of_le_of_lt (le_abs_self _)
          (hδ_f_spec n hn p hp q hq (lt_of_lt_of_le hpq_abs (min_le_right _ _)))
      · have h1 := integral_coeffBound_le hab_le hp hq hpq (hL n) hu (hU n)
        have h2 : ∫ t in p..q, ((2 + L) + 4 * ‖u t‖ ^ 2) < ε' / 2 :=
          lt_of_le_of_lt (le_abs_self _)
            (hδ_h_spec p hp q hq (lt_of_lt_of_le hpq_abs (min_le_left _ _)))
        have h3 : ∫ t in a..b, ‖U n t - u t‖ ^ 2 < ε' / 8 := hN₀ n (Nat.le_of_not_lt hn)
        linarith
    have hMε' : ε' * M < ε := by
      have hpos : 0 < M + 1 := by linarith
      have : ε' * (M + 1) = ε := div_mul_cancel₀ ε hpos.ne'
      nlinarith
    calc
      ‖V n q - V n p‖ ≤ ∫ t in p..q, coeffBound (U n) (Λ n) t * ‖V n t‖ := hstep
      _ ≤ (∫ t in p..q, coeffBound (U n) (Λ n) t) * M := hint_le
      _ ≤ ε' * M := mul_le_mul_of_nonneg_right hcg_lt.le hM_nn
      _ < ε := hMε'
  rcases le_total x y with hle | hle
  · rw [norm_sub_rev]
    exact haux x hx y hy hle hxy
  · rw [abs_sub_comm] at hxy
    exact haux y hy x hx hle hxy

private lemma exists_uniform_subseq
    {a b : ℝ} (hab : a < b) {V : ℕ → ℝ → Eigenstate}
    (hV_cont : ∀ n, ContinuousOn (V n) (Set.Icc a b))
    (hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ x ∈ Set.Icc a b, ‖V n x‖ ≤ M)
    (heq : ∀ ε > 0, ∃ δ > 0, ∀ n, ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
      |x - y| < δ → ‖V n x - V n y‖ < ε) :
    ∃ (v : ℝ → Eigenstate) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn v (Set.Icc a b) ∧
        TendstoUniformlyOn (V ∘ φ) v atTop (Set.Icc a b) := by
  obtain ⟨M, _, hM⟩ := hM_ex
  let F : ℕ → BoundedContinuousFunction (Set.Icc a b) Eigenstate := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x : Set.Icc a b => V n x.1, (hV_cont n).domRestrict⟩
  have hF_apply : ∀ n (x : Set.Icc a b), F n x = V n x.1 := fun _ _ => rfl
  have hcomp_ball : IsCompact (Metric.closedBall (0 : Eigenstate) M) := isCompact_closedBall 0 M
  have hin : ∀ (f : Set.Icc a b →ᵇ Eigenstate) (x : Set.Icc a b),
      f ∈ Set.range F → f x ∈ Metric.closedBall (0 : Eigenstate) M := by
    rintro f x ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hF_apply]
    exact hM n x.1 x.2
  have hequi : Equicontinuous ((↑) : Set.range F → Set.Icc a b → Eigenstate) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := heq ε hε
    refine ⟨δ, hδ, fun x hx ⟨f, hf⟩ => ?_⟩
    rcases hf with ⟨n, rfl⟩
    change dist (F n x₀) (F n x) < ε
    rw [hF_apply, hF_apply, dist_eq_norm]
    have hdist : |x₀.1 - x.1| < δ := by
      rw [abs_sub_comm]
      simpa [Subtype.dist_eq, Real.dist_eq] using hx
    exact hδ_spec n x₀.1 x₀.2 x.1 x.2 hdist
  have hcomp : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall (0 : Eigenstate) M)
      hcomp_ball (Set.range F) hin hequi
  obtain ⟨g, _, φ, hφ_mono, hφ_tend⟩ :=
    hcomp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
  let v : ℝ → Eigenstate := fun x => g (Set.projIcc a b hab.le x)
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    (g.continuous.comp continuous_projIcc).continuousOn
  have hv_eq : ∀ x (hx : x ∈ Set.Icc a b), v x = g ⟨x, hx⟩ := by
    intro x hx
    simp only [v, Set.projIcc_of_mem hab.le hx]
  have hunif : TendstoUniformlyOn (V ∘ φ) v atTop (Set.Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hφ_tend
    obtain ⟨N, hN⟩ := hφ_tend ε hε
    rw [eventually_atTop]
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [hv_eq x hx, Function.comp_apply, ← hF_apply (φ n) ⟨x, hx⟩, dist_comm]
    exact lt_of_le_of_lt
      (BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : Set.Icc a b)) (hN n hn)
  exact ⟨v, φ, hφ_mono, hv_cont, hunif⟩

private lemma isNormalizedEigenstate_of_tendstoUniformlyOn
    {a b : ℝ} (hab : a < b) {B : BoundaryMap} {u : ℝ → ℂ} {U : ℕ → ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b)))
    (hU : ∀ n, MemLp (U n) 2 (volume.restrict (Set.Icc a b)))
    (hU_conv : Tendsto (fun n => eLpNorm (U n - u) 2 (volume.restrict (Set.Icc a b))) atTop (𝓝 0))
    {eigenvalue : ℂ} {Λ : ℕ → ℂ} (hΛ : Tendsto Λ atTop (𝓝 eigenvalue))
    {V : ℕ → ℝ → Eigenstate}
    (hV : ∀ n, OMA.S_mo_464411.IsNormalizedEigenstate a b B (U n) (Λ n) (V n))
    {v : ℝ → Eigenstate} (hv_cont : ContinuousOn v (Set.Icc a b))
    (hunif : TendstoUniformlyOn V v atTop (Set.Icc a b)) :
    OMA.S_mo_464411.IsNormalizedEigenstate a b B u eigenvalue v := by
  have hab_le : a ≤ b := hab.le
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab_le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab_le, le_rfl⟩
  have hpt : ∀ x ∈ Set.Icc a b, Tendsto (fun n => V n x) atTop (𝓝 (v x)) := fun x hx =>
    hunif.tendsto_at hx
  have hnorm_a : ‖v a‖ = 1 := by
    have h1 : Tendsto (fun n => ‖V n a‖) atTop (𝓝 ‖v a‖) := (hpt a ha_mem).norm
    have h2 : (fun n => ‖V n a‖) = fun _ => (1 : ℝ) := funext fun n => (hV n).2.1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hB_eq : B (v a, v b) = 0 := by
    have h1 : Tendsto (fun n => B (V n a, V n b)) atTop (𝓝 (B (v a, v b))) :=
      B.continuous.continuousAt.tendsto.comp ((hpt a ha_mem).prodMk_nhds (hpt b hb_mem))
    have h2 : (fun n => B (V n a, V n b)) = fun _ => (0 : Eigenstate) := funext fun n => (hV n).2.2.1
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Bound on `‖Λ n‖` and `∫ ‖U n - u‖ ^ 2`
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ n, ‖Λ n‖ ≤ L := by
    obtain ⟨C, hC⟩ := (hΛ.norm).isBoundedUnder_le
    rw [eventually_map, eventually_atTop] at hC
    obtain ⟨N, hN⟩ := hC
    obtain ⟨L, _, hL⟩ := exists_bound_of_eventually_le hN
    exact ⟨L, hL⟩
  have hsq_conv := tendsto_integral_sq_norm_sub hab_le hu hU hU_conv
  obtain ⟨D, hD_nn, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ n, ∫ t in a..b, ‖U n t - u t‖ ^ 2 ≤ D := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsq_conv.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨D, hD_ge, hD⟩ :=
      exists_bound_of_eventually_le (f := fun n => ∫ t in a..b, ‖U n t - u t‖ ^ 2)
        (C := 1) (N := N) (fun n hn => (hN n hn).le)
    exact ⟨D, le_trans zero_le_one hD_ge, hD⟩
  have hu_sq_int := integrableOn_sq_norm_of_memLp hu
  have hfin : volume (Set.Icc a b) < ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  set Iu : ℝ := ∫ t in a..b, ‖u t‖ ^ 2
  have hIu_nn : 0 ≤ Iu := intervalIntegral.integral_nonneg hab_le fun t _ => sq_nonneg _
  set Cg : ℝ := (2 + L) * (b - a) + 4 * Iu + 4 * D
  have hCg_bound : ∀ n, ∫ t in a..b, coeffBound (U n) (Λ n) t ≤ Cg := by
    intro n
    have h1 := integral_coeffBound_le hab_le ha_mem hb_mem hab_le (hL n) hu (hU n)
    have h2 : ∫ t in a..b, ((2 + L) + 4 * ‖u t‖ ^ 2) = (2 + L) * (b - a) + 4 * Iu := by
      rw [intervalIntegral.integral_add
        (intervalIntegrable_of_integrableOn_Icc (integrableOn_const hfin.ne) ha_mem hb_mem)
        (intervalIntegrable_of_integrableOn_Icc (hu_sq_int.const_mul 4) ha_mem hb_mem),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a),
        intervalIntegral.integral_const_mul]
    have h3 := hD n
    dsimp only [Cg]
    linarith
  have hCg_nn : 0 ≤ Cg :=
    (intervalIntegral.integral_nonneg hab_le fun t _ => coeffBound_nonneg (U 0) (Λ 0) t).trans
      (hCg_bound 0)
  set Ksum : ℝ := 8 * Iu + 2 * D
  have hKsum_nn : 0 ≤ Ksum := by positivity
  have hKsum_bound : ∀ n, ∫ t in a..b, ‖U n t + u t‖ ^ 2 ≤ Ksum := by
    intro n
    have hsum_int : IntegrableOn (fun t => ‖U n t + u t‖ ^ 2) (Set.Icc a b) volume := by
      simpa [Pi.add_apply] using integrableOn_sq_norm_of_memLp ((hU n).add hu)
    have hdiff_int : IntegrableOn (fun t => ‖U n t - u t‖ ^ 2) (Set.Icc a b) volume := by
      simpa [Pi.sub_apply] using integrableOn_sq_norm_of_memLp ((hU n).sub hu)
    have hpt_le : ∀ t, ‖U n t + u t‖ ^ 2 ≤ 8 * ‖u t‖ ^ 2 + 2 * ‖U n t - u t‖ ^ 2 := by
      intro t
      have htri : ‖U n t + u t‖ ≤ 2 * ‖u t‖ + ‖U n t - u t‖ := by
        have heq : U n t + u t = (u t + u t) + (U n t - u t) := by abel
        calc
          ‖U n t + u t‖ = ‖(u t + u t) + (U n t - u t)‖ := by rw [← heq]
          _ ≤ ‖u t + u t‖ + ‖U n t - u t‖ := norm_add_le _ _
          _ ≤ (‖u t‖ + ‖u t‖) + ‖U n t - u t‖ := by linarith [norm_add_le (u t) (u t)]
          _ = 2 * ‖u t‖ + ‖U n t - u t‖ := by ring
      nlinarith [sq_nonneg (2 * ‖u t‖ - ‖U n t - u t‖), norm_nonneg (U n t + u t),
        norm_nonneg (u t), norm_nonneg (U n t - u t)]
    have hmono :
        ∫ t in a..b, ‖U n t + u t‖ ^ 2 ≤
          ∫ t in a..b, (8 * ‖u t‖ ^ 2 + 2 * ‖U n t - u t‖ ^ 2) :=
      intervalIntegral.integral_mono_on hab_le
        (intervalIntegrable_of_integrableOn_Icc hsum_int ha_mem hb_mem)
        (intervalIntegrable_of_integrableOn_Icc
          ((hu_sq_int.const_mul 8).add (hdiff_int.const_mul 2)) ha_mem hb_mem)
        (fun t _ => hpt_le t)
    rw [intervalIntegral.integral_add
      (intervalIntegrable_of_integrableOn_Icc (hu_sq_int.const_mul 8) ha_mem hb_mem)
      (intervalIntegrable_of_integrableOn_Icc (hdiff_int.const_mul 2) ha_mem hb_mem),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hDn := hD n
    dsimp only [Ksum, Iu] at *
    linarith
  obtain ⟨Mv_raw, hMv_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
  set Mv : ℝ := max Mv_raw 0
  have hMv_nn : 0 ≤ Mv := le_max_right _ _
  have hMv : ∀ t ∈ Set.Icc a b, ‖v t‖ ≤ Mv := fun t ht => (hMv_raw t ht).trans (le_max_left _ _)
  -- Prove the integral equation at every `x ∈ Set.Icc a b`
  refine ⟨hv_cont, hnorm_a, hB_eq, fun x hx => ?_⟩
  have hint_lim :
      Tendsto (fun n => ∫ t in a..x, OMA.S_mo_464411.system (U n) (Λ n) t (V n t))
        atTop (𝓝 (∫ t in a..x, OMA.S_mo_464411.system u eigenvalue t (v t))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ₁ : ℝ := ε / (4 * (Cg + 1))
    have hδ₁ : 0 < δ₁ := by positivity
    rw [Metric.tendstoUniformlyOn_iff] at hunif
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hunif δ₁ hδ₁)
    set r : ℝ := ε / (4 * (Mv + 1) * ((b - a) + Ksum + 1))
    have hr : 0 < r := by
      have : 0 < (b - a) + Ksum + 1 := by linarith
      positivity
    set η : ℝ := ε / (8 * (Mv + 1) * ((1 / r) + (b - a) + 1))
    have hη : 0 < η := by
      have : 0 < (1 / r) + (b - a) + 1 := by positivity
      positivity
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hsq_conv.eventually (gt_mem_nhds hη))
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hΛ η hη
    refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hsys_n := integrableOn_system_of_memLp (hU n) (Λ n) (hV n).1
    have hsys_lim := integrableOn_system_of_memLp hu eigenvalue hv_cont
    have hsys_nv := integrableOn_system_of_memLp (hU n) (Λ n) hv_cont
    have hsys_vdiff :
        IntegrableOn (fun t => OMA.S_mo_464411.system (U n) (Λ n) t (V n t - v t))
          (Set.Icc a b) volume :=
      integrableOn_system_of_memLp (hU n) (Λ n) ((hV n).1.sub hv_cont)
    have hsys_pdiff :
        IntegrableOn
          (fun t => OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
            OMA.S_mo_464411.system u eigenvalue t (v t))
          (Set.Icc a b) volume :=
      hsys_nv.sub hsys_lim
    rw [dist_eq_norm, ← intervalIntegral.integral_sub
      (intervalIntegrable_of_integrableOn_Icc hsys_n ha_mem hx)
      (intervalIntegrable_of_integrableOn_Icc hsys_lim ha_mem hx)]
    have hsplit :
        ∫ t in a..x,
            (OMA.S_mo_464411.system (U n) (Λ n) t (V n t) -
              OMA.S_mo_464411.system u eigenvalue t (v t)) =
          (∫ t in a..x, OMA.S_mo_464411.system (U n) (Λ n) t (V n t - v t)) +
            (∫ t in a..x,
              (OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
                OMA.S_mo_464411.system u eigenvalue t (v t))) := by
      rw [← intervalIntegral.integral_add
        (intervalIntegrable_of_integrableOn_Icc hsys_vdiff ha_mem hx)
        (intervalIntegrable_of_integrableOn_Icc hsys_pdiff ha_mem hx)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← system_sub]
      abel
    rw [hsplit]
    -- Term 1 bound
    have hterm1 :
        ‖∫ t in a..x, OMA.S_mo_464411.system (U n) (Λ n) t (V n t - v t)‖ ≤ δ₁ * Cg := by
      have hint_d := integrableOn_system_of_memLp (hU n) (Λ n) ((hV n).1.sub hv_cont)
      have hcg_int := integrableOn_coeffBound_of_memLp (hU n) (Λ n)
      have h1 :
          ‖∫ t in a..x, OMA.S_mo_464411.system (U n) (Λ n) t (V n t - v t)‖ ≤
            ∫ t in a..x, ‖OMA.S_mo_464411.system (U n) (Λ n) t (V n t - v t)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hx.1
      have h2 :
          ∫ t in a..x, ‖OMA.S_mo_464411.system (U n) (Λ n) t (V n t - v t)‖ ≤
            ∫ t in a..x, coeffBound (U n) (Λ n) t * δ₁ := by
        refine intervalIntegral.integral_mono_on hx.1
          (intervalIntegrable_of_integrableOn_Icc hint_d.norm ha_mem hx)
          ((intervalIntegrable_of_integrableOn_Icc hcg_int ha_mem hx).mul_const δ₁) ?_
        intro t ht
        have ht_ab : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
        have hclose : ‖V n t - v t‖ ≤ δ₁ := by
          have := hN₁ n hn1 t ht_ab
          rw [dist_eq_norm, norm_sub_rev] at this
          exact this.le
        exact (norm_system_le (U n) (Λ n) t (V n t - v t)).trans
          (mul_le_mul_of_nonneg_left hclose (coeffBound_nonneg _ _ t))
      have h3 : ∫ t in a..x, coeffBound (U n) (Λ n) t ≤ ∫ t in a..b, coeffBound (U n) (Λ n) t := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc hcg_int ha_mem hx)
          (intervalIntegrable_of_integrableOn_Icc hcg_int hx hb_mem)
        have hnn : 0 ≤ ∫ t in x..b, coeffBound (U n) (Λ n) t :=
          intervalIntegral.integral_nonneg hx.2 fun t _ => coeffBound_nonneg _ _ t
        linarith
      rw [intervalIntegral.integral_mul_const] at h2
      have h4 := hCg_bound n
      calc
        ‖∫ t in a..x, OMA.S_mo_464411.system (U n) (Λ n) t (V n t - v t)‖
            ≤ (∫ t in a..x, coeffBound (U n) (Λ n) t) * δ₁ := h1.trans h2
        _ ≤ (∫ t in a..b, coeffBound (U n) (Λ n) t) * δ₁ :=
          mul_le_mul_of_nonneg_right h3 hδ₁.le
        _ ≤ Cg * δ₁ := mul_le_mul_of_nonneg_right h4 hδ₁.le
        _ = δ₁ * Cg := mul_comm _ _
    -- Term 2 bound
    have hterm2 :
        ‖∫ t in a..x,
            (OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
              OMA.S_mo_464411.system u eigenvalue t (v t))‖ ≤
          Mv * ((b - a) * ‖Λ n - eigenvalue‖ +
            (1 / r) * (∫ t in a..b, ‖U n t - u t‖ ^ 2) +
            (r / 2) * ((b - a) + Ksum)) := by
      have hdiff_sq_int : IntegrableOn (fun t => ‖U n t - u t‖ ^ 2) (Set.Icc a b) volume := by
        simpa [Pi.sub_apply] using integrableOn_sq_norm_of_memLp ((hU n).sub hu)
      have hsum_sq_int : IntegrableOn (fun t => ‖U n t + u t‖ ^ 2) (Set.Icc a b) volume := by
        simpa [Pi.add_apply] using integrableOn_sq_norm_of_memLp ((hU n).add hu)
      let dom : ℝ → ℝ := fun t =>
        Mv * ((‖Λ n - eigenvalue‖ + r / 2) +
          (1 / r) * ‖U n t - u t‖ ^ 2 + (r / 2) * ‖U n t + u t‖ ^ 2)
      have hdom_nn : ∀ t, 0 ≤ dom t := fun t => by
        dsimp only [dom]
        positivity
      have hconst_int :
          IntegrableOn (fun _ : ℝ => ‖Λ n - eigenvalue‖ + r / 2) (Set.Icc a b) volume :=
        integrableOn_const hfin.ne
      have hpart1_int :
          IntegrableOn (fun t : ℝ => (‖Λ n - eigenvalue‖ + r / 2) + (1 / r) * ‖U n t - u t‖ ^ 2)
            (Set.Icc a b) volume :=
        hconst_int.add (hdiff_sq_int.const_mul (1 / r))
      have hpart2_int :
          IntegrableOn (fun t : ℝ => (r / 2) * ‖U n t + u t‖ ^ 2) (Set.Icc a b) volume :=
        hsum_sq_int.const_mul (r / 2)
      have hdom_int : IntegrableOn dom (Set.Icc a b) volume := by
        dsimp only [dom]
        exact (hpart1_int.add hpart2_int).const_mul Mv
      have hpt_dom :
          ∀ t ∈ Set.Icc a x,
            ‖OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
              OMA.S_mo_464411.system u eigenvalue t (v t)‖ ≤ dom t := by
        intro t ht
        have ht_ab : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans hx.2⟩
        have h1 := norm_system_param_diff_le (U n) u (Λ n) eigenvalue t (v t)
        have h2 :
            ‖U n t - u t‖ ≤ ‖U n t - u t‖ ^ 2 / (2 * r) + r / 2 := by
          have hsq : 0 ≤ (‖U n t - u t‖ - r) ^ 2 := sq_nonneg _
          have hr2 : 0 < 2 * r := by positivity
          rw [div_add', le_div_iff₀ hr2]
          · nlinarith
          · exact hr2.ne'
        have h3 :
            ‖U n t - u t‖ * ‖U n t + u t‖ ≤
              ‖U n t - u t‖ ^ 2 / (2 * r) + (r / 2) * ‖U n t + u t‖ ^ 2 := by
          have hsq : 0 ≤ (‖U n t - u t‖ - r * ‖U n t + u t‖) ^ 2 := sq_nonneg _
          have hr2 : 0 < 2 * r := by positivity
          rw [div_add', le_div_iff₀ hr2]
          · nlinarith
          · exact hr2.ne'
        have h4 :
            ‖U n t - u t‖ ^ 2 / (2 * r) + ‖U n t - u t‖ ^ 2 / (2 * r) =
              (1 / r) * ‖U n t - u t‖ ^ 2 := by
          field_simp [hr.ne']
          ring
        have hsum_le :
            ‖Λ n - eigenvalue‖ + ‖U n t - u t‖ + ‖U n t - u t‖ * ‖U n t + u t‖ ≤
              (‖Λ n - eigenvalue‖ + r / 2) + (1 / r) * ‖U n t - u t‖ ^ 2 +
                (r / 2) * ‖U n t + u t‖ ^ 2 := by linarith
        have hfac_nn :
            0 ≤ ‖Λ n - eigenvalue‖ + ‖U n t - u t‖ + ‖U n t - u t‖ * ‖U n t + u t‖ := by
          positivity
        calc
          ‖OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
              OMA.S_mo_464411.system u eigenvalue t (v t)‖
              ≤ (‖Λ n - eigenvalue‖ + ‖U n t - u t‖ + ‖U n t - u t‖ * ‖U n t + u t‖) * ‖v t‖ := h1
          _ ≤ (‖Λ n - eigenvalue‖ + ‖U n t - u t‖ + ‖U n t - u t‖ * ‖U n t + u t‖) * Mv :=
            mul_le_mul_of_nonneg_left (hMv t ht_ab) hfac_nn
          _ ≤ ((‖Λ n - eigenvalue‖ + r / 2) + (1 / r) * ‖U n t - u t‖ ^ 2 +
                (r / 2) * ‖U n t + u t‖ ^ 2) * Mv :=
            mul_le_mul_of_nonneg_right hsum_le hMv_nn
          _ = dom t := by dsimp only [dom]; ring
      have hint1 :
          ‖∫ t in a..x,
              (OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
                OMA.S_mo_464411.system u eigenvalue t (v t))‖ ≤ ∫ t in a..x, dom t := by
        calc
          ‖∫ t in a..x,
              (OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
                OMA.S_mo_464411.system u eigenvalue t (v t))‖
              ≤ ∫ t in a..x,
                  ‖OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
                    OMA.S_mo_464411.system u eigenvalue t (v t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
          _ ≤ ∫ t in a..x, dom t :=
            intervalIntegral.integral_mono_on hx.1
              (intervalIntegrable_of_integrableOn_Icc (hsys_nv.sub hsys_lim).norm ha_mem hx)
              (intervalIntegrable_of_integrableOn_Icc hdom_int ha_mem hx)
              hpt_dom
      have hint2 : ∫ t in a..x, dom t ≤ ∫ t in a..b, dom t := by
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_integrableOn_Icc hdom_int ha_mem hx)
          (intervalIntegrable_of_integrableOn_Icc hdom_int hx hb_mem)
        have hnn : 0 ≤ ∫ t in x..b, dom t :=
          intervalIntegral.integral_nonneg hx.2 fun t _ => hdom_nn t
        linarith
      have hint_eval :
          ∫ t in a..b, dom t =
            Mv * ((b - a) * (‖Λ n - eigenvalue‖ + r / 2) +
              (1 / r) * (∫ t in a..b, ‖U n t - u t‖ ^ 2) +
              (r / 2) * (∫ t in a..b, ‖U n t + u t‖ ^ 2)) := by
        dsimp only [dom]
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            (intervalIntegrable_of_integrableOn_Icc hpart1_int ha_mem hb_mem)
            (intervalIntegrable_of_integrableOn_Icc hpart2_int ha_mem hb_mem),
          intervalIntegral.integral_add
            (intervalIntegrable_of_integrableOn_Icc hconst_int ha_mem hb_mem)
            (intervalIntegrable_of_integrableOn_Icc (hdiff_sq_int.const_mul (1 / r)) ha_mem hb_mem),
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      calc
        ‖∫ t in a..x,
            (OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
              OMA.S_mo_464411.system u eigenvalue t (v t))‖
            ≤ ∫ t in a..b, dom t := hint1.trans hint2
        _ = Mv * ((b - a) * (‖Λ n - eigenvalue‖ + r / 2) +
              (1 / r) * (∫ t in a..b, ‖U n t - u t‖ ^ 2) +
              (r / 2) * (∫ t in a..b, ‖U n t + u t‖ ^ 2)) := hint_eval
        _ ≤ Mv * ((b - a) * ‖Λ n - eigenvalue‖ +
              (1 / r) * (∫ t in a..b, ‖U n t - u t‖ ^ 2) +
              (r / 2) * ((b - a) + Ksum)) := by
          have hKs := hKsum_bound n
          refine mul_le_mul_of_nonneg_left ?_ hMv_nn
          nlinarith [hr, hKs]
    -- Combine bounds to get `< ε`
    have h1_lt : δ₁ * Cg < ε / 4 := by
      have hpos : 0 < 4 * (Cg + 1) := by linarith
      have : δ₁ * (4 * (Cg + 1)) = ε := div_mul_cancel₀ ε hpos.ne'
      nlinarith [hδ₁, hCg_nn]
    have hlam_lt : ‖Λ n - eigenvalue‖ < η := by
      simpa [dist_eq_norm] using hN₃ n hn3
    have hsq_lt : ∫ t in a..b, ‖U n t - u t‖ ^ 2 < η := hN₂ n hn2
    have h2a_lt : Mv * ((r / 2) * ((b - a) + Ksum)) < ε / 4 := by
      have hpos : 0 < 4 * (Mv + 1) * ((b - a) + Ksum + 1) := by
        have : 0 < (b - a) + Ksum + 1 := by linarith
        positivity
      have : r * (4 * (Mv + 1) * ((b - a) + Ksum + 1)) = ε := div_mul_cancel₀ ε hpos.ne'
      have hnn : 0 ≤ (b - a) + Ksum := by linarith
      nlinarith [hr, hMv_nn]
    have h2b_lt :
        Mv * ((b - a) * ‖Λ n - eigenvalue‖ + (1 / r) * (∫ t in a..b, ‖U n t - u t‖ ^ 2)) < ε / 4 := by
      have hpos : 0 < 8 * (Mv + 1) * ((1 / r) + (b - a) + 1) := by
        have : 0 < (1 / r) + (b - a) + 1 := by positivity
        positivity
      have : η * (8 * (Mv + 1) * ((1 / r) + (b - a) + 1)) = ε := div_mul_cancel₀ ε hpos.ne'
      have hnn1 : 0 ≤ b - a := sub_nonneg.mpr hab_le
      have hnn2 : 0 ≤ 1 / r := by positivity
      have hcomb :
          (b - a) * ‖Λ n - eigenvalue‖ + (1 / r) * (∫ t in a..b, ‖U n t - u t‖ ^ 2) ≤
            ((1 / r) + (b - a)) * η := by
        nlinarith [hlam_lt, hsq_lt]
      nlinarith [hη, hMv_nn]
    calc
      ‖(∫ t in a..x, OMA.S_mo_464411.system (U n) (Λ n) t (V n t - v t)) +
          (∫ t in a..x,
            (OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
              OMA.S_mo_464411.system u eigenvalue t (v t)))‖
          ≤ ‖∫ t in a..x, OMA.S_mo_464411.system (U n) (Λ n) t (V n t - v t)‖ +
              ‖∫ t in a..x,
                (OMA.S_mo_464411.system (U n) (Λ n) t (v t) -
                  OMA.S_mo_464411.system u eigenvalue t (v t))‖ := norm_add_le _ _
      _ < ε := by linarith
  have hRHS :
      Tendsto (fun n => V n a + ∫ t in a..x, OMA.S_mo_464411.system (U n) (Λ n) t (V n t))
        atTop (𝓝 (v a + ∫ t in a..x, OMA.S_mo_464411.system u eigenvalue t (v t))) :=
    (hpt a ha_mem).add hint_lim
  have hLHS : Tendsto (fun n => V n x) atTop (𝓝 (v x)) := hpt x hx
  have heq_fun :
      (fun n => V n x) =
        fun n => V n a + ∫ t in a..x, OMA.S_mo_464411.system (U n) (Λ n) t (V n t) :=
    funext fun n => (hV n).2.2.2 x hx
  rw [heq_fun] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

private lemma convergesOn_of_tendstoUniformlyOn {a b : ℝ} {W : ℕ → ℝ → Eigenstate}
    {v : ℝ → Eigenstate} (hunif : TendstoUniformlyOn W v atTop (Set.Icc a b)) :
    OMA.S_mo_464411.ConvergesOn a b W v := by
  refine ⟨hunif, ?_⟩
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  have hμ_lt_top : μ Set.univ < ⊤ := by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  set c : ℝ≥0∞ := μ Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹
  have hc_ne_top : c ≠ ⊤ := by
    refine (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμ_lt_top.ne).ne
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hcont : ContinuousAt (fun δ : ℝ => c * ENNReal.ofReal δ) 0 :=
    (ENNReal.continuous_const_mul hc_ne_top).continuousAt.comp ENNReal.continuous_ofReal.continuousAt
  have hzero : c * ENNReal.ofReal 0 = 0 := by simp
  have hnhds : ∀ᶠ δ : ℝ in 𝓝 0, c * ENNReal.ofReal δ < ε := by
    have h1 := hcont.tendsto.eventually (gt_mem_nhds (by simpa [hzero] using hε))
    exact h1
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨r, hr, hr_spec⟩ := hnhds
  set δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hcδ : c * ENNReal.ofReal δ < ε := hr_spec (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    dsimp only [δ]
    linarith)
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif δ hδ)
  refine ⟨N, fun n hn => ?_⟩
  have hae : ∀ᵐ x ∂μ, ‖(W n x).1 - (v x).1‖ ≤ δ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hclose := hN n hn x hx
    rw [dist_eq_norm, norm_sub_rev] at hclose
    have hfst : ‖(W n x).1 - (v x).1‖ ≤ ‖W n x - v x‖ :=
      norm_fst_le_eigenstate (W n x - v x)
    exact hfst.trans hclose.le
  exact (MeasureTheory.eLpNorm_le_of_ae_bound hae).trans hcδ.le

private lemma exists_subseq_converges
    {a b : ℝ} (hab : a < b) {B : BoundaryMap} {u : ℝ → ℂ} {U : ℕ → ℝ → ℂ}
    (hu : MemLp u 2 (volume.restrict (Set.Icc a b)))
    (hU : ∀ n, MemLp (U n) 2 (volume.restrict (Set.Icc a b)))
    (hU_conv : Tendsto (fun n => eLpNorm (U n - u) 2 (volume.restrict (Set.Icc a b))) atTop (𝓝 0))
    {eigenvalue : ℂ} {Λ : ℕ → ℂ} (hΛ : Tendsto Λ atTop (𝓝 eigenvalue))
    {V : ℕ → ℝ → Eigenstate}
    (hV : ∀ n, OMA.S_mo_464411.IsNormalizedEigenstate a b B (U n) (Λ n) (V n)) :
    ∃ (v : ℝ → Eigenstate) (φ : ℕ → ℕ),
      StrictMono φ ∧ OMA.S_mo_464411.IsNormalizedEigenstate a b B u eigenvalue v ∧
        OMA.S_mo_464411.ConvergesOn a b (V ∘ φ) v := by
  obtain ⟨hM, heq⟩ := exists_uniform_bound_and_equicontinuous hab hu hU hU_conv hΛ hV
  obtain ⟨v, φ, hφ_mono, hv_cont, hunif⟩ :=
    exists_uniform_subseq hab (fun n => (hV n).1) hM heq
  have hv_eig : OMA.S_mo_464411.IsNormalizedEigenstate a b B u eigenvalue v :=
    isNormalizedEigenstate_of_tendstoUniformlyOn hab hu (fun n => hU (φ n))
      (hU_conv.comp hφ_mono.tendsto_atTop) (hΛ.comp hφ_mono.tendsto_atTop)
      (fun n => hV (φ n)) hv_cont hunif
  exact ⟨v, φ, hφ_mono, hv_eig, convergesOn_of_tendstoUniformlyOn hunif⟩

private lemma exists_strictMono_of_forall_exists {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, P (ψ k) := by
  choose f hf_ge hfP using h
  let ψ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev => f (prev + 1))
  have hmono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (hf_ge (ψ k + 1))
  have hP : ∀ k, P (ψ k) := by
    intro k
    cases k with
    | zero => exact hfP 0
    | succ k => exact hfP (ψ k + 1)
  exact ⟨ψ, hmono, hP⟩

private theorem main_proof :
    ∀ (a b : ℝ), a < b → ∀ (B : BoundaryMap) (u : ℝ → ℂ) (U : ℕ → ℝ → ℂ),
      let μ := volume.restrict (Set.Icc a b)
      MemLp u 2 μ → (∀ n, ContDiff ℝ ∞ (U n)) → (∀ n, MemLp (U n) 2 μ) →
      Tendsto (fun n => eLpNorm (U n - u) 2 μ) atTop (𝓝 0) →
      ∀ (eigenvalue : ℂ) (Λ : ℕ → ℂ), Tendsto Λ atTop (𝓝 eigenvalue) →
        ∀ V : ℕ → ℝ → Eigenstate,
          (∀ n, OMA.S_mo_464411.IsNormalizedEigenstate a b B (U n) (Λ n) (V n)) →
          (∃ (v : ℝ → Eigenstate) (φ : ℕ → ℕ),
            StrictMono φ ∧ OMA.S_mo_464411.IsNormalizedEigenstate a b B u eigenvalue v ∧
              OMA.S_mo_464411.ConvergesOn a b (V ∘ φ) v) ∧
          ∀ v₀ : Eigenstate, Tendsto (fun n => V n a) atTop (𝓝 v₀) →
            ∃ v : ℝ → Eigenstate,
              v a = v₀ ∧ OMA.S_mo_464411.IsNormalizedEigenstate a b B u eigenvalue v ∧
                OMA.S_mo_464411.ConvergesOn a b V v := by
  intro a b hab B u U μ hu _hU_smooth hU hU_conv eigenvalue Λ hΛ V hV
  have hpart1 := exists_subseq_converges hab hu hU hU_conv hΛ hV
  refine ⟨hpart1, ?_⟩
  intro v₀ hv₀
  obtain ⟨v, φ, hφ_mono, hv_eig, hv_conv⟩ := hpart1
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
  have hva : v a = v₀ := by
    have h1 : Tendsto (fun n => V (φ n) a) atTop (𝓝 (v a)) := hv_conv.1.tendsto_at ha_mem
    have h2 : Tendsto (fun n => V (φ n) a) atTop (𝓝 v₀) := hv₀.comp hφ_mono.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hunif_full : TendstoUniformlyOn V v atTop (Set.Icc a b) := by
    by_contra hnot
    rw [Metric.tendstoUniformlyOn_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨ψ, hψ_mono, hψ⟩ := exists_strictMono_of_forall_exists hfreq
    obtain ⟨v', η, hη_mono, hv'_eig, hv'_conv⟩ :=
      exists_subseq_converges hab hu (fun k => hU (ψ k))
        (hU_conv.comp hψ_mono.tendsto_atTop) (hΛ.comp hψ_mono.tendsto_atTop)
        (fun k => hV (ψ k))
    have hv'a : v' a = v₀ := by
      have h1 : Tendsto (fun k => V (ψ (η k)) a) atTop (𝓝 (v' a)) :=
        hv'_conv.1.tendsto_at ha_mem
      have h2 : Tendsto (fun k => V (ψ (η k)) a) atTop (𝓝 v₀) :=
        hv₀.comp (hψ_mono.comp hη_mono).tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hv'_eq_v : ∀ x ∈ Set.Icc a b, v' x = v x :=
      volterra_unique hab.le hu hv'_eig.1 hv_eig.1 (hv'a.trans hva.symm)
        hv'_eig.2.2.2 hv_eig.2.2.2
    have hclose := (Metric.tendstoUniformlyOn_iff.mp hv'_conv.1) ε hε
    rw [eventually_atTop] at hclose
    obtain ⟨K, hK⟩ := hclose
    obtain ⟨x, hx, hge⟩ := hψ (η K)
    have hlt := hK K le_rfl x hx
    rw [hv'_eq_v x hx] at hlt
    exact not_lt_of_ge hge hlt
  exact ⟨v, hva, hv_eig, convergesOn_of_tendstoUniformlyOn hunif_full⟩

end Mo464411Proof

theorem OMA.solution : type_of% @OMA.S_mo_464411.main :=
  Mo464411Proof.main_proof
