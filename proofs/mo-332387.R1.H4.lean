import OMAReductions.R_mo_332387_R1

/-!
Proof of `OMA.R_mo_332387_R1.H4`:
  ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x / ((1 + x^2) * (1 + x * y)) = Real.pi * Real.log 2 / 8.

1. For each x in [0, 1], the inner integral over y in [0, 1] evaluates by the fundamental
   theorem of calculus with antiderivative y |-> Real.log (1 + x * y) / (1 + x^2) to
   Real.log (1 + x) / (1 + x^2).
2. Applying the involutive substitution g(u) = (1 - u) / (1 + u) on [0, 1] gives
   -I = I - Real.log 2 * ∫ u in 0..1, 1 / (1 + u^2) = I - Real.log 2 * (Real.pi / 4),
   whence I = Real.pi * Real.log 2 / 8.
-/

namespace OMA.P_mo_332387_R1_H4

open MeasureTheory

private lemma inner_integral {x : ℝ} (hx0 : 0 ≤ x) :
    (∫ y in (0 : ℝ)..1, x / ((1 + x ^ 2) * (1 + x * y))) =
      Real.log (1 + x) / (1 + x ^ 2) := by
  have h1x2 : 1 + x ^ 2 ≠ 0 := by positivity
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.log (1 + x * t) / (1 + x ^ 2))
        (x / ((1 + x ^ 2) * (1 + x * y))) y := by
    intro y hy
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hy
    have hpos : 0 < 1 + x * y := by nlinarith [hy.1]
    have h1 : HasDerivAt (fun t : ℝ => 1 + x * t) x y := by
      simpa using (hasDerivAt_id y |>.const_mul x |>.const_add 1)
    have h2 : HasDerivAt (fun t : ℝ => Real.log (1 + x * t)) (x / (1 + x * y)) y :=
      h1.log hpos.ne'
    have h3 := h2.div_const (1 + x ^ 2)
    refine h3.congr_deriv ?_
    rw [div_div, mul_comm (1 + x * y) (1 + x ^ 2)]
  have hint : IntervalIntegrable (fun y : ℝ => x / ((1 + x ^ 2) * (1 + x * y))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    refine continuousOn_const.div ?_ ?_
    · exact continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    · intro y hy
      have hpos : 0 < 1 + x * y := by nlinarith [hy.1]
      exact mul_ne_zero h1x2 hpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

private lemma integral_inv_one_add_sq_zero_one :
    (∫ u in (0 : ℝ)..1, 1 / (1 + u ^ 2)) = Real.pi / 4 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := by
    intro u _
    simpa [one_div] using Real.hasDerivAt_arctan u
  have hint : IntervalIntegrable (fun u : ℝ => 1 / (1 + u ^ 2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    refine continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2)) ?_
    intro u _
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    Real.arctan_one, Real.arctan_zero, sub_zero]

end OMA.P_mo_332387_R1_H4

theorem OMA.solution : OMA.R_mo_332387_R1.H4 := by
  unfold OMA.R_mo_332387_R1.H4
  have hstep1 :
      (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, x / ((1 + x ^ 2) * (1 + x * y))) =
        ∫ x in (0 : ℝ)..1, Real.log (1 + x) / (1 + x ^ 2) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hx
    exact OMA.P_mo_332387_R1_H4.inner_integral hx.1
  rw [hstep1]
  let f : ℝ → ℝ := fun x => Real.log (1 + x) / (1 + x ^ 2)
  let g : ℝ → ℝ := fun u => (1 - u) / (1 + u)
  let g' : ℝ → ℝ := fun u => -2 / (1 + u) ^ 2
  have hg_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' u) u := by
    intro u hu
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    have h1u : 1 + u ≠ 0 := by linarith [hu.1]
    have hnum : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id u).neg.const_add (1 : ℝ)
    have hden : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
      simpa using (hasDerivAt_id u).const_add (1 : ℝ)
    have hq := hnum.div hden h1u
    refine hq.congr_deriv ?_
    dsimp [g']
    field_simp
    ring
  have hg'_cont : ContinuousOn g' (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    refine continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) ?_
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    positivity
  have hf_cont : ContinuousOn f (g '' Set.uIcc (0 : ℝ) 1) := by
    have hsub : g '' Set.uIcc (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
      have h1u : 0 < 1 + u := by linarith [hu.1]
      dsimp [g]
      constructor
      · exact div_nonneg (by linarith [hu.2]) h1u.le
      · rw [div_le_one h1u]; linarith [hu.1]
    refine (ContinuousOn.div ?_ ?_ ?_).mono hsub
    · refine ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_
      intro x hx; linarith [hx.1]
    · exact continuousOn_const.add (continuousOn_id.pow 2)
    · intro x _; positivity
  have hsubst := intervalIntegral.integral_comp_mul_deriv' hg_deriv hg'_cont hf_cont
  have hg0 : g 0 = 1 := by norm_num [g]
  have hg1 : g 1 = 0 := by norm_num [g]
  rw [hg0, hg1, intervalIntegral.integral_symm 0 1] at hsubst
  have hpoint : Set.EqOn (fun u => f (g u) * g' u)
      (fun u => f u - Real.log 2 * (1 / (1 + u ^ 2))) (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have h1u2 : 0 < 1 + u ^ 2 := by positivity
    have h1g : 1 + g u = 2 / (1 + u) := by
      dsimp [g]; field_simp; ring
    have hlog : Real.log (1 + g u) = Real.log 2 - Real.log (1 + u) := by
      rw [h1g, Real.log_div (by norm_num) h1u.ne']
    have hden : 1 + (g u) ^ 2 = 2 * (1 + u ^ 2) / (1 + u) ^ 2 := by
      dsimp [g]; field_simp; ring
    dsimp [f, g']
    rw [hlog, hden]
    field_simp
    ring
  have hint_f : IntervalIntegrable f MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    refine ContinuousOn.div ?_ (continuousOn_const.add (continuousOn_id.pow 2)) (fun _ _ => by positivity)
    exact ContinuousOn.log (continuousOn_const.add continuousOn_id) (fun x hx => by linarith [hx.1])
  have hint_inv : IntervalIntegrable (fun u : ℝ => Real.log 2 * (1 / (1 + u ^ 2)))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    refine continuousOn_const.mul (continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2)) ?_)
    intro u _; positivity
  have hcalc : (∫ u in (0 : ℝ)..1, f (g u) * g' u) =
      (∫ u in (0 : ℝ)..1, f u) - Real.log 2 * (Real.pi / 4) := by
    rw [intervalIntegral.integral_congr hpoint,
      intervalIntegral.integral_sub hint_f hint_inv,
      intervalIntegral.integral_const_mul,
      OMA.P_mo_332387_R1_H4.integral_inv_one_add_sq_zero_one]
  have heq : (∫ u in (0 : ℝ)..1, f u) - Real.log 2 * (Real.pi / 4) =
      -(∫ x in (0 : ℝ)..1, f x) := hcalc.symm.trans hsubst
  change (∫ x in (0 : ℝ)..1, f x) = Real.pi * Real.log 2 / 8
  linarith
