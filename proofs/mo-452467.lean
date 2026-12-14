import OMAStatements.S_mo_452467
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

theorem OMA.solution : type_of% @OMA.S_mo_452467.main := by
  intro a b μ hab u u' u'' hu1 hu2 hcu'' hua hub heig
  have hcu' : Continuous u' := continuous_iff_continuousAt.mpr fun x => (hu2 x).continuousAt
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu1 x).continuousAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hu1 x) (fun x _ => hu2 x)
    (hcu'.intervalIntegrable a b) (hcu''.intervalIntegrable a b)
  simp only [hua, hub, zero_mul, sub_zero, zero_sub] at hibp
  have hkin : ∫ x in a..b, -(u'' x * u x) = ∫ x in a..b, (u' x) ^ 2 := by
    have h1 : ∫ x in a..b, -(u'' x * u x) = -∫ x in a..b, u x * u'' x := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [h1, hibp, neg_neg]
    exact intervalIntegral.integral_congr fun x _ => (sq (u' x)).symm
  have hid : (∫ x in a..b, (u' x) ^ 2) + (∫ x in a..b, x ^ 2 * (u x) ^ 2) =
      μ * ∫ x in a..b, (u x) ^ 2 := by
    rw [← hkin, ← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x => -(u'' x * u x)).intervalIntegrable a b)
      ((by fun_prop : Continuous fun x => x ^ 2 * (u x) ^ 2).intervalIntegrable a b),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hx := heig x
    calc -(u'' x * u x) + x ^ 2 * (u x) ^ 2
        = (-u'' x + x ^ 2 * u x) * u x := by ring
      _ = (μ * u x) * u x := by rw [hx]
      _ = μ * (u x) ^ 2 := by ring
  refine ⟨hid, ?_⟩
  have hpot : 0 ≤ ∫ x in a..b, x ^ 2 * (u x) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun x _ => mul_nonneg (sq_nonneg x) (sq_nonneg (u x))
  linarith
