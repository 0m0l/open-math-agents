import OMAStatements.S_mo_202357
import Mathlib

theorem X202357_L1 (G : ℝ → ℝ → ℝ) (hG : ContDiff ℝ 1 (fun p : ℝ × ℝ => G p.1 p.2)) (z0 : ℝ) :
    IntervalIntegrable (fun t => deriv (fun w => G w t) z0) MeasureTheory.volume 0 1 ∧
    deriv (fun z => ∫ t in (0:ℝ)..1, G z t) z0 = ∫ t in (0:ℝ)..1, deriv (fun w => G w t) z0 := by
  set Gf : ℝ × ℝ → ℝ := fun p => G p.1 p.2 with hGf
  have hdiff : Differentiable ℝ Gf := hG.differentiable (by norm_num)
  have hd : ∀ z t, HasDerivAt (fun w => G w t) (fderiv ℝ Gf (z, t) (1, 0)) z := by
    intro z t
    have h1 : HasFDerivAt Gf (fderiv ℝ Gf (z, t)) (z, t) := (hdiff (z, t)).hasFDerivAt
    have h2 : HasDerivAt (fun w : ℝ => (w, t)) ((1 : ℝ), (0 : ℝ)) z :=
      (hasDerivAt_id z).prodMk (hasDerivAt_const z t)
    exact h1.comp_hasDerivAt z h2
  have hcont : Continuous (fun p : ℝ × ℝ => fderiv ℝ Gf p (1, 0)) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcG : ∀ z, Continuous (fun t => G z t) := fun z =>
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨K, hK⟩ := (isCompact_closedBall z0 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
    |>.exists_bound_of_continuousOn hcont.continuousOn
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := 1) (F := G)
    (F' := fun x t => fderiv ℝ Gf (x, t) (1, 0)) (x₀ := z0) (bound := fun _ => K)
    (Metric.ball_mem_nhds z0 one_pos)
    (Filter.Eventually.of_forall (fun x => (hcG x).aestronglyMeasurable))
    ((hcG z0).intervalIntegrable 0 1)
    ((hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun t ht x hx => by
      apply hK
      refine ⟨Metric.ball_subset_closedBall hx, ?_⟩
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact ⟨ht.1.le, ht.2⟩))
    intervalIntegrable_const
    (Filter.Eventually.of_forall (fun t _ x _ => hd x t))
  have he : ∀ t, deriv (fun w => G w t) z0 = fderiv ℝ Gf (z0, t) (1, 0) := fun t => (hd z0 t).deriv
  simp only [he]
  exact ⟨key.1, key.2.deriv⟩

theorem X202357_D (F : ℝ → ℝ → ℝ → ℝ) (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2))
    (s r t : ℝ) :
    DifferentiableAt ℝ (fun w => F w r t) s ∧ DifferentiableAt ℝ (fun w => F s w t) r ∧
      DifferentiableAt ℝ (fun w => F s r w) t := by
  have hd : Differentiable ℝ (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) := hF.differentiable (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have h : DifferentiableAt ℝ (fun w : ℝ => (w, r, t)) s := by fun_prop
    exact (hd _).comp s h
  · have h : DifferentiableAt ℝ (fun w : ℝ => (s, w, t)) r := by fun_prop
    exact (hd _).comp r h
  · have h : DifferentiableAt ℝ (fun w : ℝ => (s, r, w)) t := by fun_prop
    exact (hd _).comp t h

open OMA.S_mo_202357 in
theorem OMA.solution : type_of% @OMA.S_mo_202357.main := by
  intro A B C P Q hA hB hC hP hQ h1 h2 h3 s r
  have φ1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.1, r, p.2)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  have φ2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (s, p.1, p.2)) :=
    contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
  have hG1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => B p.1 r p.2 - Q p.1 r p.2) :=
    (hB.comp φ1).sub (hQ.comp φ1)
  have hG2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => A s p.1 p.2 - P s p.1 p.2) :=
    (hA.comp φ2).sub (hP.comp φ2)
  obtain ⟨i1, e1⟩ := X202357_L1 (fun z t => B z r t - Q z r t) hG1 s
  obtain ⟨i2, e2⟩ := X202357_L1 (fun z t => A s z t - P s z t) hG2 r
  rw [e1, e2, ← intervalIntegral.integral_sub i1 i2]
  have hpt : ∀ t, deriv (fun w => B w r t - Q w r t) s - deriv (fun w => A s w t - P s w t) r
      = dt C s r t := by
    intro t
    rw [deriv_fun_sub (X202357_D B hB s r t).1 (X202357_D Q hQ s r t).1,
      deriv_fun_sub (X202357_D A hA s r t).2.1 (X202357_D P hP s r t).2.1]
    have a1 := h1 s r t
    have a2 := h2 s r t
    simp only [ds, dr, dt] at a1 a2 ⊢
    linarith
  simp only [hpt]
  have hint : IntervalIntegrable (fun t => dt C s r t) MeasureTheory.volume 0 1 := by
    have := i1.sub i2
    refine this.congr ?_
    exact fun t _ => hpt t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => C s r t)
    (f' := fun t => dt C s r t) (fun t _ => ((X202357_D C hC s r t).2.2).hasDerivAt) hint]
  rw [h3]; ring
