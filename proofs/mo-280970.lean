import OMAStatements.S_mo_280970

/-! The radial criterion is the one proved by @RGerhardt-Pressmind for MO 280970.
On the compact interval, the exponential weight and its reciprocal are
continuous multipliers. Removing the weight leaves the power integral at zero.
Source: https://github.com/lefttosolve2/open-math-agents/blob/5bef4c5fe5d2b1b26fc9ba7ab143ec237ec2a3b2/proofs/mo-280970.lean
-/

open OMA.S_mo_280970 Real MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_280970.main := by
  intro ν k _
  let power (u : ℝ) := u ^ (ν / 2 - 1 - k)
  have strip : IntegrableOn (radial ν k) (Set.Ioo 0 1) ↔ IntegrableOn power (Set.Ioo 0 1) := by
    have interval (f : ℝ → ℝ) : IntegrableOn f (Set.Ioo 0 1) ↔ IntervalIntegrable f volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (f := f) zero_le_one).symm
    rw [interval (radial ν k), interval power]
    constructor
    · intro h
      simpa only [radial, power, mul_assoc, ← exp_add, neg_div, neg_add_cancel, exp_zero, mul_one] using
        h.mul_continuousOn (g := fun u => exp (u / 2)) (by fun_prop)
    · exact fun h => h.mul_continuousOn (g := fun u => exp (-u / 2)) (by fun_prop)
  rw [strip, intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)]
  constructor <;> intro h <;> linarith
