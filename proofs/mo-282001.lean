import OMAStatements.S_mo_282001
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_282001.main := by
  intro u f a b c g₀ g₁ ha hb hc hu _hf hode h₀ h₁
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have h01' : (0 : ℝ) ≠ 1 := by norm_num
  have hdu : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hcu := hu.continuous
  have hu' : ContDiff ℝ 1 (deriv u) := hu.deriv'
  have hcu' := hu'.continuous
  have hcu'' : Continuous (deriv (deriv u)) := by
    have h : ContDiff ℝ 0 (deriv (deriv u)) := hu'.deriv'
    exact h.continuous
  have hD : Continuous (fun x => (deriv u x) ^ 2) := hcu'.pow 2
  have hU : Continuous (fun x => (u x) ^ 2) := hcu.pow 2
  have hM : Continuous (fun x => u x * deriv (deriv u) x) := hcu.mul hcu''
  have hparts :
      (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) +
        (∫ x in (0 : ℝ)..1, u x * deriv (deriv u) x) =
        u 1 * deriv u 1 - u 0 * deriv u 0 := by
    rw [← intervalIntegral.integral_add (hD.intervalIntegrable 0 1)
      (hM.intervalIntegrable 0 1)]
    simpa only [pow_two] using
      (intervalIntegral.integral_deriv_mul_eq_sub
        (fun x _ => (hdu x).hasDerivAt)
        (fun x _ => (hu'.differentiable_one x).hasDerivAt)
        (hcu'.intervalIntegrable 0 1) (hcu''.intervalIntegrable 0 1))
  have hforce :
      (∫ x in (0 : ℝ)..1, f x * u x) =
        c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) -
        (∫ x in (0 : ℝ)..1, u x * deriv (deriv u) x) := by
    calc
      _ = ∫ x in (0 : ℝ)..1, c * (u x) ^ 2 - u x * deriv (deriv u) x := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le h01]
        intro x hx
        linear_combination -(u x) * hode x hx
      _ = _ := by
        have h : Continuous (fun x => c * (u x) ^ 2) := continuous_const.mul hU
        rw [intervalIntegral.integral_sub (h.intervalIntegrable 0 1)
          (hM.intervalIntegrable 0 1), intervalIntegral.integral_const_mul]
  have hboundary :
      u 1 * deriv u 1 - u 0 * deriv u 0 =
        (g₀ * u 0 + g₁ * u 1 - b * ((u 0) ^ 2 + (u 1) ^ 2)) / a := by
    apply (eq_div_iff ha.ne').2
    linear_combination u 0 * h₀ + u 1 * h₁
  have henergy :
      (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) +
        c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) +
        (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) =
        (∫ x in (0 : ℝ)..1, f x * u x) + (1 / a) * (g₀ * u 0 + g₁ * u 1) := by
    linear_combination hparts - hforce + hboundary
  refine ⟨henergy, ?_, ?_, ?_⟩
  · intro hfzero hg₀ hg₁
    have hF : (∫ x in (0 : ℝ)..1, f x * u x) = 0 := by
      calc
        _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le h01]
          intro x hx
          change f x * u x = 0
          rw [hfzero x hx, zero_mul]
        _ = 0 := by simp
    rw [hF, hg₀, hg₁] at henergy
    simp only [zero_mul, add_zero, mul_zero] at henergy
    have hnD : 0 ≤ ∫ x in (0 : ℝ)..1, (deriv u x) ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall h01 (fun x => sq_nonneg _)
    have hnC : 0 ≤ c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) :=
      mul_nonneg hc (intervalIntegral.integral_nonneg_of_forall h01 (fun x => sq_nonneg _))
    have hnB : 0 ≤ (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) :=
      mul_nonneg (div_nonneg hb.le ha.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hDzero : (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) = 0 := by linarith
    have hBzero : (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) = 0 := by linarith
    have hends := (mul_eq_zero.mp hBzero).resolve_left (div_pos hb ha).ne'
    have hzero : u 0 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hends, sq_nonneg (u 0), sq_nonneg (u 1)]
    have hae :
        (fun x => (deriv u x) ^ 2) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae h01
        (Filter.Eventually.of_forall (fun x => sq_nonneg (deriv u x)))
        (hD.intervalIntegrable 0 1)).1 hDzero
    rw [restrict_Ioc_eq_restrict_Icc] at hae
    have heq := Measure.eqOn_Icc_of_ae_eq volume h01' hae
      hD.continuousOn (continuous_const.continuousOn : ContinuousOn (fun _ : ℝ => (0 : ℝ)) _)
    intro x hx
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hFTC := intervalIntegral.integral_deriv_eq_sub
      (fun y _ => hdu y) (hcu'.intervalIntegrable 0 x)
    have hxint : (∫ y in (0 : ℝ)..x, deriv u y) = 0 := by
      calc
        _ = ∫ _ in (0 : ℝ)..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le hx0]
          intro y hy
          exact sq_eq_zero_iff.mp (heq ⟨hy.1, hy.2.trans hx1⟩)
        _ = 0 := by simp
    linarith only [hFTC, hxint, hzero]
  · have hyoung :
        (1 / a) * (g₀ * u 0 + g₁ * u 1) ≤
          (b / (2 * a)) * ((u 0) ^ 2 + (u 1) ^ 2) +
          (1 / (2 * a * b)) * (g₀ ^ 2 + g₁ ^ 2) := by
      rw [← sub_nonneg]
      calc
        0 ≤ ((g₀ - b * u 0) ^ 2 + (g₁ - b * u 1) ^ 2) / (2 * a * b) :=
          div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
        _ = _ := by
          field_simp [ha.ne', hb.ne']
          <;> ring
    have hcoef : b / a = b / (2 * a) + b / (2 * a) := by
      field_simp
      <;> ring
    rw [hcoef, add_mul] at henergy
    linarith only [henergy, hyoung]
  · intro x hx
    have h : deriv (deriv u) x = -f x + c * u x := by
      linarith only [hode x hx]
    rw [h]
    simpa only [abs_neg, abs_mul, abs_of_nonneg hc] using abs_add_le (-f x) (c * u x)
