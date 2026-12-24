import OMAStatements.S_mo_466297
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open OMA.S_mo_466297
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_466297.main := by
  intro E normGroup normSpace complete r a b g hr ha hab hg hgc y z hy hz
  let lengths : Set ℝ := {L | ∃ (γ γ' : ℝ → E),
    γ 0 = y ∧ γ 1 = z ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ < r) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t) ∧
    ContinuousOn γ' (Set.Icc 0 1) ∧
    ContinuousOn (fun t => Real.sqrt (g (γ t) (γ' t))) (Set.Icc 0 1) ∧
    L = ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (γ' t))}
  change a * ‖y - z‖ ≤ sInf lengths ∧ sInf lengths ≤ b * ‖y - z‖
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hb : 0 ≤ b := ha.le.trans hab
  have sqrt_bounds (x v : E) (hx : ‖x‖ < r) :
      a * ‖v‖ ≤ Real.sqrt (g x v) ∧ Real.sqrt (g x v) ≤ b * ‖v‖ := by
    obtain ⟨hlo, hhi⟩ := hg x hx v
    rw [← mul_pow] at hlo hhi
    exact ⟨by simpa only [Real.sqrt_sq (mul_nonneg ha.le (norm_nonneg v))]
              using Real.sqrt_le_sqrt hlo,
           by simpa only [Real.sqrt_sq (mul_nonneg hb (norm_nonneg v))]
              using Real.sqrt_le_sqrt hhi⟩
  have lower : ∀ L ∈ lengths, a * ‖y - z‖ ≤ L := by
    intro L hL
    obtain ⟨γ, γ', hyγ, hzγ, hγ, hd, hdc, hsc, rfl⟩ := hL
    have displacement : (∫ t in (0 : ℝ)..1, γ' t) = z - y := by
      have hdu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
        simpa only [Set.uIcc_of_le h01] using hd
      simpa only [hyγ, hzγ] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hdu (hdc.intervalIntegrable_of_Icc h01)
    have distance_le : ‖y - z‖ ≤ ∫ t in (0 : ℝ)..1, ‖γ' t‖ := by
      rw [norm_sub_rev y z, ← displacement]
      exact intervalIntegral.norm_integral_le_integral_norm h01
    calc
      a * ‖y - z‖ ≤ a * (∫ t in (0 : ℝ)..1, ‖γ' t‖) :=
        mul_le_mul_of_nonneg_left distance_le ha.le
      _ = ∫ t in (0 : ℝ)..1, a * ‖γ' t‖ := (intervalIntegral.integral_const_mul a _).symm
      _ ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (γ' t)) :=
        intervalIntegral.integral_mono_on h01
          ((continuousOn_const.mul hdc.norm).intervalIntegrable_of_Icc h01)
          (hsc.intervalIntegrable_of_Icc h01) (fun t ht => (sqrt_bounds _ _ (hγ t ht)).1)
  let segment : ℝ → E := AffineMap.lineMap y z
  have hseg : Set.MapsTo segment (Set.Icc 0 1) {x : E | ‖x‖ < r} := by
    intro t ht
    have hyb : y ∈ Metric.ball (0 : E) r := by simpa only [Metric.mem_ball, dist_zero_right]
    have hzb : z ∈ Metric.ball (0 : E) r := by simpa only [Metric.mem_ball, dist_zero_right]
    change ‖AffineMap.lineMap y z t‖ < r
    simpa only [Metric.mem_ball, dist_zero_right] using
      (convex_ball (0 : E) r).lineMap_mem hyb hzb ht
  have hderiv (t : ℝ) : HasDerivAt segment (z - y) t := AffineMap.hasDerivAt_lineMap
  have hc : ContinuousOn (fun t => Real.sqrt (g (segment t) (z - y))) (Set.Icc 0 1) :=
    Real.continuous_sqrt.comp_continuousOn
      ((hgc (z - y)).comp (fun t _ => (hderiv t).continuousAt.continuousWithinAt) hseg)
  let segmentLength := ∫ t in (0 : ℝ)..1, Real.sqrt (g (segment t) (z - y))
  have hmem : segmentLength ∈ lengths :=
    ⟨segment, fun _ => z - y, by simp [segment], by simp [segment],
      fun _ ht => hseg ht, fun t _ => hderiv t, continuousOn_const, hc, rfl⟩
  have hbounded : BddBelow lengths := ⟨a * ‖y - z‖, fun _ hL => lower _ hL⟩
  refine ⟨le_csInf ⟨segmentLength, hmem⟩ lower, (csInf_le hbounded hmem).trans ?_⟩
  calc
    segmentLength ≤ ∫ _ : ℝ in (0 : ℝ)..1, b * ‖z - y‖ :=
      intervalIntegral.integral_mono_on h01 (hc.intervalIntegrable_of_Icc h01)
        (continuousOn_const.intervalIntegrable_of_Icc h01)
        (fun t ht => (sqrt_bounds _ _ (hseg ht)).2)
    _ = b * ‖y - z‖ := by simp [intervalIntegral.integral_const, norm_sub_rev z y]
