import OMAStatements.S_mo_322052
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

open OMA.S_mo_322052
open Filter Set Topology MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_322052.main := by
  intro L u ux uxx ut gR gL hL hu hut huxx _ _ htime hspace heq hzero hflux
  have hu_slice (t : ℝ) : Continuous (u t) :=
    hu.comp (continuous_const.prodMk continuous_id)
  have ht_slice (x : ℝ) : Continuous (fun s => ut s x) :=
    hut.comp (continuous_id.prodMk continuous_const)
  have hmass (t : ℝ) : (∫ x in (0 : ℝ)..L, u t x) =
      ∫ s in (0 : ℝ)..t, (gR s - gL s) := by
    have htime_int (x : ℝ) : (∫ s in (0 : ℝ)..t, ut s x) = u t x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => htime s x) ((ht_slice x).intervalIntegrable _ _), hzero, sub_zero]
    have hspace_int (s : ℝ) : (∫ x in (0 : ℝ)..L, ut s x) = gR s - gL s := by
      simp_rw [heq s]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hspace s x) ((huxx s).intervalIntegrable _ _),
        (hflux s).1, (hflux s).2]
    have hrect : IntegrableOn (Function.uncurry ut) (uIoc 0 t ×ˢ uIoc 0 L) :=
      (hut.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    calc
      (∫ x in (0 : ℝ)..L, u t x) =
          ∫ x in (0 : ℝ)..L, (∫ s in (0 : ℝ)..t, ut s x) :=
        intervalIntegral.integral_congr fun x _ => (htime_int x).symm
      _ = ∫ s in (0 : ℝ)..t, (∫ x in (0 : ℝ)..L, ut s x) :=
        (intervalIntegral_intervalIntegral_swap hrect).symm
      _ = ∫ s in (0 : ℝ)..t, (gR s - gL s) :=
        intervalIntegral.integral_congr fun s _ => hspace_int s
  have bound (f : ℝ → ℝ) (C : ℝ) (hf : ∀ x ∈ Icc (0 : ℝ) L, |f x| ≤ C) :
      |∫ x in (0 : ℝ)..L, f x| ≤ C * L := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := 0) (b := L) (C := C) fun x hx =>
        (Real.norm_eq_abs (f x)).symm ▸ hf x (by
          simpa only [uIcc_of_le hL.le] using uIoc_subset_uIcc hx)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hL] using h
  refine ⟨hmass, ?_, ?_⟩
  · intro C hC t ht
    rw [← hmass]
    exact bound (u t) C (hC t ht)
  · intro c hc
    refine Metric.tendsto_nhds.2 fun ε hε => eventually_atTop.2 ?_
    obtain ⟨T, hT⟩ := hc ((ε / 2) / L) (div_pos (half_pos hε) hL)
    refine ⟨T, fun t ht => ?_⟩
    rw [Real.dist_eq, ← hmass]
    have hconst : (∫ _ in (0 : ℝ)..L, c) = c * L := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [← hconst, ← intervalIntegral.integral_sub
      ((hu_slice t).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
    exact (bound _ _ (hT t ht)).trans_lt (by
      rw [div_mul_cancel₀ _ hL.ne']
      exact half_lt_self hε)
