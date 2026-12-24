import OMAStatements.S_mo_407624
import Mathlib

/-!
Monotonicity gives a common upper bound for the real parts.
Bound each complex power by the corresponding exponential, then sum by the triangle inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407624.main := by
  intro x T y c A B θ φ Z ht hx hc _ hb hθ mθ hφ mφ hz he hw
  have hx1 := ht.trans hx
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < T := by linarith
  have hl := Real.log_nonneg hx1
  let u := 2 * T + 1
  let D := Real.exp (-c * θ u * Real.log x / φ u)
  have hd : 0 ≤ D := (Real.exp_pos _).le
  have hpow (z : ℂ) (h : z ∈ Z) : ‖(x : ℂ) ^ z‖ ≤ x * D := by
    let v := 2 * |z.im| + 1
    have hv : 0 ≤ v := by unfold v; positivity
    have hvu : v ≤ u := by unfold v u; linarith [(hz z h).1]
    have hr : z.re ≤ 1 - c * θ u / φ u := by
      apply (hz z h).2.trans
      apply sub_le_sub_left
      exact div_le_div₀ (mul_pos hc (hθ v hv)).le
        (mul_le_mul_of_nonneg_left (mθ v u hv hvu) hc.le) (hφ v hv) (mφ v u hv hvu)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Real.rpow_def_of_pos hx0]
    calc
      _ ≤ Real.exp (Real.log x * (1 - c * θ u / φ u)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hl)
      _ = x * D := by
        rw [show Real.log x * (1 - c * θ u / φ u) =
          Real.log x + -c * θ u * Real.log x / φ u by ring, Real.exp_add, Real.exp_log hx0]
  let s := ∑ z ∈ Z, (x : ℂ) ^ z / z
  have hs : ‖s‖ ≤ B * x * Real.log x ^ 2 * D := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ z ∈ Z, x * D * ‖z‖⁻¹ := by
        apply Finset.sum_le_sum
        intro z h
        rw [norm_div, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hpow z h) (by positivity)
      _ ≤ x * D * (B * Real.log x ^ 2) := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply hw.trans
        have hlog := Real.log_le_log ht0 hx
        have hn := Real.log_nonneg ht
        gcongr
      _ = _ := by ring
  calc
    _ = ‖((y : ℂ) - x + s) - s‖ := by
      rw [add_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add he hs).trans_eq (add_comm _ _))
