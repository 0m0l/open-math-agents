import OMAStatements.S_mo_80631
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_80631.main := by
  intro u u' u'' lam hu hu' hcu'' h0 h1 ⟨x₀, hx₀, hux₀⟩ hode
  have hcu : ContinuousOn u (Set.Icc 0 1) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have hcu' : ContinuousOn u' (Set.Icc 0 1) := fun x hx =>
    (hu' x hx).continuousAt.continuousWithinAt
  have hcexp : ContinuousOn (fun x : ℝ => Real.exp (-x ^ 2 / 2)) (Set.Icc 0 1) := by
    fun_prop
  have hc1 : ContinuousOn (fun x : ℝ => Real.exp (-x ^ 2 / 2) * (u' x) ^ 2) (Set.Icc 0 1) :=
    hcexp.mul (hcu'.pow 2)
  have hc0 : ContinuousOn (fun x : ℝ => Real.exp (-x ^ 2 / 2) * (u x) ^ 2) (Set.Icc 0 1) :=
    hcexp.mul (hcu.pow 2)
  have hint1 : IntervalIntegrable (fun x : ℝ => Real.exp (-x ^ 2 / 2) * (u' x) ^ 2) volume 0 1 :=
    hc1.intervalIntegrable_of_Icc zero_le_one
  have hint0 : IntervalIntegrable (fun x : ℝ => Real.exp (-x ^ 2 / 2) * (u x) ^ 2) volume 0 1 :=
    hc0.intervalIntegrable_of_Icc zero_le_one
  have hFderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2) * u t * u' t)
        (Real.exp (-x ^ 2 / 2) * (u' x) ^ 2 - lam * (Real.exp (-x ^ 2 / 2) * (u x) ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
        (Real.exp (-x ^ 2 / 2) * (-x)) x := by
      have hsq : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        have h2 := (h1.fun_neg).div_const (2 : ℝ)
        refine h2.congr_deriv ?_
        ring
      exact hsq.exp
    have hprod := (hexp.mul (hu x hx)).mul (hu' x hx)
    refine hprod.congr_deriv ?_
    simp only [Pi.mul_apply]
    have hde := hode x hx
    calc (Real.exp (-x ^ 2 / 2) * -x * u x + Real.exp (-x ^ 2 / 2) * u' x) * u' x +
          Real.exp (-x ^ 2 / 2) * u x * u'' x
        = Real.exp (-x ^ 2 / 2) * u' x ^ 2 +
          Real.exp (-x ^ 2 / 2) * u x * (u'' x - x * u' x) := by ring
      _ = Real.exp (-x ^ 2 / 2) * u' x ^ 2 +
          Real.exp (-x ^ 2 / 2) * u x * (-lam * u x) := by rw [hde]
      _ = Real.exp (-x ^ 2 / 2) * u' x ^ 2 -
          lam * (Real.exp (-x ^ 2 / 2) * u x ^ 2) := by ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv (hint1.sub (hint0.const_mul lam))
  have hF01 : Real.exp (-(1 : ℝ) ^ 2 / 2) * u 1 * u' 1 -
      Real.exp (-(0 : ℝ) ^ 2 / 2) * u 0 * u' 0 = 0 := by
    rw [h0, h1]
    ring
  rw [hF01, intervalIntegral.integral_sub hint1 (hint0.const_mul lam),
    intervalIntegral.integral_const_mul] at hftc
  have heq : (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2) * (u' x) ^ 2) =
      lam * (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2) * (u x) ^ 2) := sub_eq_zero.mp hftc
  have hI0_pos : 0 < ∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2) * (u x) ^ 2 := by
    refine intervalIntegral.integral_pos zero_lt_one hc0
      (fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ⟨x₀, hx₀, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hux₀)⟩
  have hex_u' : ∃ x₁ ∈ Set.Icc (0 : ℝ) 1, u' x₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := u) (f' := u') (a := 0) (b := x₀)
      (fun x hx => hu x (by
        rw [Set.uIcc_of_le hx₀.1] at hx
        exact ⟨hx.1, hx.2.trans hx₀.2⟩))
      ((hcu'.mono (Set.Icc_subset_Icc le_rfl hx₀.2)).intervalIntegrable_of_Icc hx₀.1)
    have hzero : ∫ x in (0 : ℝ)..x₀, u' x = 0 := by
      have hcongr : Set.EqOn u' (fun _ => 0) (Set.uIcc (0 : ℝ) x₀) := fun x hx => by
        rw [Set.uIcc_of_le hx₀.1] at hx
        exact hall x ⟨hx.1, hx.2.trans hx₀.2⟩
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [h0, sub_zero] at hftc_u
    exact hux₀ (hftc_u.symm.trans hzero)
  obtain ⟨x₁, hx₁, hux₁⟩ := hex_u'
  have hI1_pos : 0 < ∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2 / 2) * (u' x) ^ 2 := by
    refine intervalIntegral.integral_pos zero_lt_one hc1
      (fun x _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      ⟨x₁, hx₁, mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hux₁)⟩
  exact ⟨heq, by nlinarith⟩
