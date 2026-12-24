import OMAReductions.R_mo_359854_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Filter
open scoped Topology ENNReal

private theorem translation_continuous (u : ℝ → ℝ) (hu : Integrable u) :
    Continuous (fun s : ℝ => ∫ x, ‖u (x - s) - u x‖) := by
  let U : ℝ →₁[volume] ℝ := (memLp_one_iff_integrable.mpr hu).toLp u
  have hU : (U : ℝ → ℝ) =ᵐ[volume] u := MemLp.coeFn_toLp _
  let tr (s : ℝ) : C(ℝ, ℝ) := ⟨fun x => x - s, continuous_id.sub continuous_const⟩
  have htr : Continuous tr := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × ℝ => p.2 - p.1)
    fun_prop
  have hm (s : ℝ) : MeasurePreserving (tr s) volume volume :=
    measurePreserving_sub_right volume s
  let V (s : ℝ) : ℝ →₁[volume] ℝ := Lp.compMeasurePreserving (tr s) (hm s) U
  have hV : Continuous V :=
    Continuous.compMeasurePreservingLp continuous_const htr hm (by simp)
  have heq (s : ℝ) : ‖V s - U‖ = ∫ x, ‖u (x - s) - u x‖ := by
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (V s) U, Lp.coeFn_compMeasurePreserving U (hm s),
      (hm s).quasiMeasurePreserving.ae_eq_comp hU, hU] with x h₁ h₂ h₃ h₄
    change V s x = U (x - s) at h₂
    change U (x - s) = u (x - s) at h₃
    change (V s - U) x = V s x - U x at h₁
    rw [h₁, h₂, h₃, h₄]
  have hc : Continuous (fun s => ‖V s - U‖) := (hV.sub continuous_const).norm
  simpa only [heq] using hc

private theorem translation_bound (u : ℝ → ℝ) (hu : Integrable u) (s : ℝ) :
    (∫ x, ‖u (x - s) - u x‖) ≤ 2 * ∫ x, ‖u x‖ := by
  calc
    (∫ x, ‖u (x - s) - u x‖) ≤ ∫ x, ‖u (x - s)‖ + ‖u x‖ := by
      exact integral_mono ((hu.comp_sub_right s).sub hu).norm
        ((hu.norm.comp_sub_right s).add hu.norm) (fun x => norm_sub_le _ _)
    _ = _ := by
      rw [integral_add (hu.norm.comp_sub_right s) hu.norm,
        integral_sub_right_eq_self (fun x => ‖u x‖) s, two_mul]

private theorem dilation_substitution (K u : ℝ → ℝ) {l : ℝ} (hl : 0 < l) (x : ℝ) :
    (∫ t, l * K (l * (x - t)) * u t) = ∫ y, K y * u (x - y / l) := by
  let F : ℝ → ℝ := fun y => K y * u (x - y / l)
  calc
    (∫ t, l * K (l * (x - t)) * u t) = ∫ t, l * F (l * (x - t)) := by
      congr 1
      funext t
      simp [F, mul_assoc, mul_comm l (x - t), hl.ne']
    _ = ∫ t, l * F (l * t) := integral_sub_left_eq_self (fun t => l * F (l * t)) volume x
    _ = ∫ y, F y := by
      rw [integral_const_mul, Measure.integral_comp_mul_left F l, abs_of_pos (inv_pos.mpr hl),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]

set_option maxHeartbeats 500000 in
theorem OMA.solution : OMA.R_mo_359854_R1.H1 := by
  intro K u hKm hKpos hKi hK hUm hUi
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  let Cn (n : ℕ) (x : ℝ) := ∫ t, a n * K (a n * (x - t)) * u t
  change TendstoInMeasure volume Cn atTop u
  let D (s : ℝ) : ℝ := ∫ x, ‖u (x - s) - u x‖
  let M : ℝ := 2 * ∫ x, ‖u x‖
  have hD : Continuous D := translation_continuous u hUi
  have hD0 : D 0 = 0 := by simp [D]
  have hDn (s : ℝ) : 0 ≤ D s := integral_nonneg (fun _ => norm_nonneg _)
  have hDb (s : ℝ) : D s ≤ M := translation_bound u hUi s
  let A (n : ℕ) : ℝ := ∫ y, K y * D (y / a n)
  have hA : Tendsto A atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℝ))
      (fun y => K y * M)
      (F := fun n y => K y * D (y / a n)) (f := fun _ => (0 : ℝ))
      (fun n => (hKm.mul (hD.measurable.comp (measurable_id.div_const (a n)))).aestronglyMeasurable)
      (hKi.mul_const M) ?_ ?_
    · simpa [A] using h
    · intro n
      exact ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKpos y).le (hDn _))]
        exact mul_le_mul_of_nonneg_left (hDb _) (hKpos y).le
    · exact ae_of_all _ fun y => by
        have hy : Tendsto (fun n => y / a n) atTop (𝓝 0) := by
          simpa [a, Nat.cast_add, Nat.cast_one] using
            ((tendsto_add_atTop_iff_nat 1).2 (tendsto_const_div_atTop_nhds_zero_nat y))
        simpa only [Function.comp_apply, hD0, mul_zero] using
          ((hD.continuousAt.tendsto.comp hy).const_mul (K y))
  have hCm (n : ℕ) : StronglyMeasurable (Cn n) := by
    have hm : Measurable (fun p : ℝ × ℝ => a n * K (a n * (p.1 - p.2)) * u p.2) :=
      (measurable_const.mul (hKm.comp (measurable_const.mul
        (measurable_fst.sub measurable_snd)))).mul (hUm.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right' (ν := volume)
  have hbound (n : ℕ) : Integrable (Cn n - u) ∧ (∫ x, ‖Cn n x - u x‖) ≤ A n := by
    let B : ℝ × ℝ → ℝ := fun p => K p.2 * (u (p.1 - p.2 / a n) - u p.1)
    have hBm : Measurable B := (hKm.comp measurable_snd).mul
      ((hUm.comp (measurable_fst.sub (measurable_snd.div_const _))).sub (hUm.comp measurable_fst))
    have hnorm (y : ℝ) : (∫ x, ‖B (x, y)‖) = K y * D (y / a n) := by
      simp only [B, norm_mul, Real.norm_eq_abs, abs_of_pos (hKpos y), D, integral_const_mul]
    have hBi : Integrable B (volume.prod volume) := by
      apply (integrable_prod_iff' hBm.aestronglyMeasurable).2
      refine ⟨ae_of_all _ (fun y => ((hUi.comp_sub_right (y / a n)).sub hUi).const_mul (K y)), ?_⟩
      simp only [hnorm]
      apply (hKi.mul_const M).mono (hKm.mul
        (hD.measurable.comp (measurable_id.div_const (a n)))).aestronglyMeasurable
      exact ae_of_all _ fun y => by
        change ‖K y * D (y / a n)‖ ≤ ‖K y * M‖
        have hb := mul_le_mul_of_nonneg_left (hDb (y / a n)) (hKpos y).le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKpos y).le (hDn _)), Real.norm_eq_abs]
        exact hb.trans (le_abs_self _)
    have heq : (Cn n - u) =ᵐ[volume] (fun x => ∫ y, B (x, y)) := by
      filter_upwards [hBi.prod_right_ae] with x hx
      have hKx : Integrable (fun y => K y * u x) := hKi.mul_const _
      have ht : Integrable (fun y => K y * u (x - y / a n)) := by
        refine (hx.add hKx).congr (ae_of_all _ fun y => ?_)
        change K y * (u (x - y / a n) - u x) + K y * u x = K y * u (x - y / a n)
        ring
      change Cn n x - u x = ∫ y, B (x, y)
      calc
        Cn n x - u x = (∫ y, K y * u (x - y / a n)) - ∫ y, K y * u x := by
          rw [integral_mul_const, hK, one_mul]
          exact congrArg (fun z : ℝ => z - u x)
            (dilation_substitution K u (by dsimp [a]; positivity) x)
        _ = ∫ y, B (x, y) := by
          rw [← integral_sub ht hKx]
          congr 1
          funext y
          exact (mul_sub _ _ _).symm
    have hdiff : Integrable (Cn n - u) := hBi.integral_prod_left.congr heq.symm
    refine ⟨hdiff, ?_⟩
    calc
      (∫ x, ‖Cn n x - u x‖) ≤ ∫ x, ∫ y, ‖B (x, y)‖ := by
        apply integral_mono_ae hdiff.norm hBi.integral_norm_prod_left
        filter_upwards [heq] with x hx
        rw [hx]
        exact norm_integral_le_integral_norm _
      _ = ∫ y, ∫ x, ‖B (x, y)‖ := integral_integral_swap hBi.norm
      _ = A n := by simp only [hnorm, A]
  apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (fun n => (hCm n).aestronglyMeasurable) hUi.aestronglyMeasurable
  have hAl : Tendsto (fun n => ENNReal.ofReal (A n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hA
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAl
    (fun _ => bot_le) (fun n => ?_)
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hbound n).1]
  exact ENNReal.ofReal_le_ofReal (hbound n).2
