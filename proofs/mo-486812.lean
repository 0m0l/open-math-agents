import OMAStatements.S_mo_486812
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_486812.main := by
  open MeasureTheory in
  intro L μ f u u' u'' hL hμ hcu'' hdu hdu' hu0 huL hpde
  have h0L : (0 : ℝ) ≤ L := le_of_lt hL
  have hcu' : ContinuousOn u' (Set.Icc 0 L) :=
    fun x hx => (hdu' x hx).continuousAt.continuousWithinAt
  have hcu : ContinuousOn u (Set.Icc 0 L) :=
    fun x hx => (hdu x hx).continuousAt.continuousWithinAt
  have hu''2_ii : IntervalIntegrable (fun x => u'' x ^ 2) volume 0 L := by
    have hc : ContinuousOn (fun x => u'' x ^ 2) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le h0L]; exact hcu''.pow 2
    exact hc.intervalIntegrable
  have hu'2_ii : IntervalIntegrable (fun x => u' x ^ 2) volume 0 L := by
    have hc : ContinuousOn (fun x => u' x ^ 2) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le h0L]; exact hcu'.pow 2
    exact hc.intervalIntegrable
  have hu2_ii : IntervalIntegrable (fun x => u x ^ 2) volume 0 L := by
    have hc : ContinuousOn (fun x => u x ^ 2) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le h0L]; exact hcu.pow 2
    exact hc.intervalIntegrable
  have hu''u_ii : IntervalIntegrable (fun x => u'' x * u x) volume 0 L := by
    have hc : ContinuousOn (fun x => u'' x * u x) (Set.uIcc 0 L) := by
      rw [Set.uIcc_of_le h0L]; exact hcu''.mul hcu
    exact hc.intervalIntegrable
  have hibp : ∫ x in (0 : ℝ)..L, u'' x * u x = -(∫ x in (0 : ℝ)..L, u' x ^ 2) := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t => u' t * u t) (u'' x * u x + u' x ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le h0L] at hx
      have hsq : u'' x * u x + u' x * u' x = u'' x * u x + u' x ^ 2 := by ring
      rw [← hsq]
      exact (hdu' x hx).mul (hdu x hx)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hu''u_ii.add hu'2_ii)
    rw [intervalIntegral.integral_add hu''u_ii hu'2_ii, huL, hu0, mul_zero, mul_zero, sub_self] at hftc
    linarith
  have hid : (∫ x in (0 : ℝ)..L, u'' x ^ 2) + 2 * μ * (∫ x in (0 : ℝ)..L, u' x ^ 2) +
      μ ^ 2 * (∫ x in (0 : ℝ)..L, u x ^ 2) = ∫ x in (0 : ℝ)..L, f x ^ 2 := by
    have hf_eq : ∫ x in (0 : ℝ)..L, f x ^ 2 =
        ∫ x in (0 : ℝ)..L, (u'' x ^ 2 - (2 * μ) * (u'' x * u x) + μ ^ 2 * u x ^ 2) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le h0L] at hx
      dsimp only
      rw [← hpde x hx]
      ring
    rw [hf_eq,
      intervalIntegral.integral_add (hu''2_ii.sub (hu''u_ii.const_mul (2 * μ))) (hu2_ii.const_mul (μ ^ 2)),
      intervalIntegral.integral_sub hu''2_ii (hu''u_ii.const_mul (2 * μ)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp]
    ring
  refine ⟨hid, ?_⟩
  have hnn2 : 0 ≤ ∫ x in (0 : ℝ)..L, u'' x ^ 2 :=
    intervalIntegral.integral_nonneg h0L (fun x _ => sq_nonneg _)
  have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..L, u' x ^ 2 :=
    intervalIntegral.integral_nonneg h0L (fun x _ => sq_nonneg _)
  have hnn0 : 0 ≤ ∫ x in (0 : ℝ)..L, u x ^ 2 :=
    intervalIntegral.integral_nonneg h0L (fun x _ => sq_nonneg _)
  have hle2 : ∫ x in (0 : ℝ)..L, u'' x ^ 2 ≤ ∫ x in (0 : ℝ)..L, f x ^ 2 := by
    have h1 : 0 ≤ 2 * μ * ∫ x in (0 : ℝ)..L, u' x ^ 2 := by positivity
    have h2 : 0 ≤ μ ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 := by positivity
    linarith
  have hle1 : ∫ x in (0 : ℝ)..L, u' x ^ 2 ≤ (1 / (2 * μ)) * ∫ x in (0 : ℝ)..L, f x ^ 2 := by
    have h1 : 2 * μ * ∫ x in (0 : ℝ)..L, u' x ^ 2 ≤ ∫ x in (0 : ℝ)..L, f x ^ 2 := by
      have h2 : 0 ≤ μ ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 := by positivity
      linarith
    have h2μ : 0 < 2 * μ := by positivity
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt h2μ)
    have hcancel : (2 * μ * ∫ x in (0 : ℝ)..L, u' x ^ 2) / (2 * μ) =
        ∫ x in (0 : ℝ)..L, u' x ^ 2 := by
      field_simp [ne_of_gt hμ]
    have hrhs : (∫ x in (0 : ℝ)..L, f x ^ 2) / (2 * μ) =
        (1 / (2 * μ)) * ∫ x in (0 : ℝ)..L, f x ^ 2 := by ring
    linarith
  have hle0 : ∫ x in (0 : ℝ)..L, u x ^ 2 ≤ (1 / μ ^ 2) * ∫ x in (0 : ℝ)..L, f x ^ 2 := by
    have h1 : μ ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2 ≤ ∫ x in (0 : ℝ)..L, f x ^ 2 := by
      have h2 : 0 ≤ 2 * μ * ∫ x in (0 : ℝ)..L, u' x ^ 2 := by positivity
      linarith
    have hμ2 : 0 < μ ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hμ2)
    have hcancel : (μ ^ 2 * ∫ x in (0 : ℝ)..L, u x ^ 2) / μ ^ 2 =
        ∫ x in (0 : ℝ)..L, u x ^ 2 := by
      field_simp [ne_of_gt hμ]
    have hrhs : (∫ x in (0 : ℝ)..L, f x ^ 2) / μ ^ 2 =
        (1 / μ ^ 2) * ∫ x in (0 : ℝ)..L, f x ^ 2 := by ring
    linarith
  linarith
