import OMAStatements.S_mo_237233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237233.main := by
  intro u v a hu hv pu pu2 pv
  obtain ⟨hdu, -, hu1⟩ := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (2 + 1) u from hu)
  obtain ⟨hdu1, -, hu2⟩ := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) (deriv u) from hu1)
  obtain ⟨hdu2, -, hu3⟩ := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (0 + 1) (deriv (deriv u)) from hu2)
  obtain ⟨hdv, -, hv1⟩ := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (0 + 1) v from hv)
  have cu := hdu.continuous
  have cu1 := hdu1.continuous
  have cu2 := hdu2.continuous
  have cu3 := hu3.continuous
  have cv := hdv.continuous
  have cv1 := hv1.continuous
  set u1 := deriv u
  set u2 := deriv u1
  set u3 := deriv u2
  set v1 := deriv v
  -- FTC for u*u*v
  have F1 : (∫ x in (0:ℝ)..1, (2 * u x * u1 x * v x + u x * u x * v1 x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => u x * u x * v x)
      (fun x _ => by
        have h := (((hdu x).hasDerivAt.mul (hdu x).hasDerivAt).mul (hdv x).hasDerivAt)
        exact h.congr_deriv (by simp only [Pi.mul_apply, u1, v1]; ring))
      ((by fun_prop : Continuous fun x => 2 * u x * u1 x * v x + u x * u x * v1 x).intervalIntegrable _ _)]
    have e1 : u 1 = u 0 := by simpa using pu 0
    have e2 : v 1 = v 0 := by simpa using pv 0
    simp only [e1, e2, sub_self]
  have F2 : (∫ x in (0:ℝ)..1, (u3 x * v x + u2 x * v1 x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => u2 x * v x)
      (fun x _ => ((hdu2 x).hasDerivAt.mul (hdv x).hasDerivAt))
      ((by fun_prop : Continuous fun x => u3 x * v x + u2 x * v1 x).intervalIntegrable _ _)]
    have e1 : u2 1 = u2 0 := by simpa using pu2 0
    have e2 : v 1 = v 0 := by simpa using pv 0
    simp only [e1, e2, sub_self]
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f MeasureTheory.volume 0 1 :=
    fun f hf => hf.intervalIntegrable _ _
  have hJ : (∫ x in (0:ℝ)..1, u x * (u x * v1 x - v x * u1 x)) =
      (∫ x in (0:ℝ)..1, (2 * u x * u1 x * v x + u x * u x * v1 x)) -
        3 * ∫ x in (0:ℝ)..1, u x * u1 x * v x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (ii _ (by fun_prop)) (ii _ (by fun_prop))]
    exact intervalIntegral.integral_congr (fun x _ => by ring)
  have hK : (∫ x in (0:ℝ)..1, (-3 * u x * u1 x - a * u3 x) * v x) =
      -3 * (∫ x in (0:ℝ)..1, u x * u1 x * v x) - a * ((∫ x in (0:ℝ)..1, (u3 x * v x + u2 x * v1 x))
        - ∫ x in (0:ℝ)..1, u2 x * v1 x) := by
    rw [← intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop)),
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (ii _ (by fun_prop)) (ii _ (by fun_prop))]
    exact intervalIntegral.integral_congr (fun x _ => by ring)
  rw [hJ, hK, F1, F2]
  ring
