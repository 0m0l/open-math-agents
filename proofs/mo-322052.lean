import OMAStatements.S_mo_322052
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Topology MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_322052.main := by
  intro L u ux uxx ut gR gL hL hu_cont hut_cont huxx_cont hgR_cont hgL_cont
    hut huxx hpde hu0 hbc
  let M : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..L, u t x
  -- Step 1: M'(t) = gR(t) - gL(t) via Leibniz rule + spatial FTC
  have hM_deriv : ∀ t : ℝ, HasDerivAt M (gR t - gL t) t := by
    intro t
    have hcomp : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc (0 : ℝ) L) :=
      isCompact_Icc.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hut_cont.continuousOn
    have hs : Icc (t - 1) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    have hleib := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := u) (F' := ut) (bound := fun _ => C) (μ := volume) (a := (0 : ℝ)) (b := L)
      hs
      (Filter.Eventually.of_forall fun s =>
        (hu_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hu_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 L)
      ((hut_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x hx s hs' => by
        have hx' : x ∈ Icc (0 : ℝ) L := by
          rw [uIoc_of_le (le_of_lt hL)] at hx
          exact ⟨le_of_lt hx.1, hx.2⟩
        exact hC (s, x) ⟨hs', hx'⟩)
      (continuous_const.intervalIntegrable 0 L)
      (Filter.Eventually.of_forall fun x _ s _ => hut s x)).2
    have hftc : (∫ x in (0 : ℝ)..L, ut t x) = gR t - gL t := by
      have hrew : (fun x => ut t x) = fun x => uxx t x := funext (hpde t)
      rw [hrew, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => huxx t x) ((huxx_cont t).intervalIntegrable 0 L),
        (hbc t).1, (hbc t).2]
    rwa [hftc] at hleib
  -- Step 2: Conservation law M(t) = ∫_0^t (gR(s) - gL(s)) ds
  have hcons : ∀ t : ℝ, M t = ∫ s in (0 : ℝ)..t, (gR s - gL s) := by
    intro t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := t)
      (f := M) (f' := fun s => gR s - gL s)
      (fun s _ => hM_deriv s)
      ((hgR_cont.sub hgL_cont).intervalIntegrable 0 t)
    have hM0 : M 0 = 0 := by simp [M, hu0]
    rw [hM0, sub_zero] at hftc
    exact hftc.symm
  refine ⟨hcons, ?_, ?_⟩
  · -- Step 3: Necessary boundedness condition
    intro C hC t ht
    rw [← hcons t]
    have hcont : Continuous (fun x => u t x) :=
      hu_cont.comp (continuous_const.prodMk continuous_id)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
      (f := fun x => u t x) (C := C)
      (fun x hx => by
        rw [uIoc_of_le (le_of_lt hL)] at hx
        simpa [Real.norm_eq_abs] using hC t ht x ⟨le_of_lt hx.1, hx.2⟩)
    simpa [M, Real.norm_eq_abs, abs_of_pos hL] using hnorm
  · -- Step 4: Necessary convergence condition
    intro c hunif
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε / (2 * L) := by positivity
    obtain ⟨T, hT⟩ := hunif (ε / (2 * L)) hε'
    refine ⟨T, fun t ht => ?_⟩
    rw [Real.dist_eq, ← hcons t]
    have hc_int : c * L = ∫ _ in (0 : ℝ)..L, c := by
      simp [intervalIntegral.integral_const, mul_comm]
    have hcont : Continuous (fun x => u t x) :=
      hu_cont.comp (continuous_const.prodMk continuous_id)
    rw [hc_int, ← intervalIntegral.integral_sub (hcont.intervalIntegrable 0 L)
      (continuous_const.intervalIntegrable 0 L)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := L)
      (f := fun x => u t x - c) (C := ε / (2 * L))
      (fun x hx => by
        rw [uIoc_of_le (le_of_lt hL)] at hx
        simpa [Real.norm_eq_abs] using hT t ht x ⟨le_of_lt hx.1, hx.2⟩)
    simp only [Real.norm_eq_abs, sub_zero, abs_of_pos hL] at hnorm
    have hcalc : ε / (2 * L) * L = ε / 2 := by
      have hLne : L ≠ 0 := ne_of_gt hL
      field_simp [hLne]
    linarith
