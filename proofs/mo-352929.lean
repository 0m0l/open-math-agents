import OMAStatements.S_mo_352929
import Mathlib

open MeasureTheory Set OMA.S_mo_352929

namespace OMA_Helpers

lemma powerDeriv (x p : ℝ) :
    HasDerivAt (fun y : ℝ => (1 + y ^ 2) ^ p)
      (2 * x * p * (1 + x ^ 2) ^ (p - 1)) x := by
  have h : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id' x).pow 2).const_add (1 : ℝ)
  exact h.rpow_const (Or.inl (by dsimp; positivity))

lemma pde (r : ℝ) (hr : 0 < r) :
    -(deriv (deriv resonanceProfile) r + (2 / r) * deriv resonanceProfile r) +
      resonancePotential r * resonanceProfile r = 0 := by
  have d : deriv resonanceProfile =
      fun x : ℝ => -x * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) := by
    funext x
    unfold resonanceProfile
    rw [(powerDeriv x (-(1 / 2))).deriv]
    ring_nf
  have hp : 0 < 1 + r ^ 2 := by positivity
  rw [d]
  erw [((hasDerivAt_id' r).neg.mul (powerDeriv r (-(3 / 2)))).deriv]
  unfold resonancePotential resonanceProfile
  rw [mul_assoc (-3 : ℝ), ← Real.rpow_add hp,
    show -(2 : ℝ) + -(1 / 2) = -(3 / 2) - 1 by ring]
  have e := Real.rpow_add_one hp.ne' (-(3 / 2) - 1)
  rw [sub_add_cancel] at e
  dsimp
  rw [e]
  field_simp
  ring

lemma tail (x a : ℝ) (hx : 0 < x) :
    x ^ 2 * (x ^ 2) ^ (-a - 1) = x ^ (-2 * a) := by
  rw [mul_comm, ← Real.rpow_add_one (by positivity : x ^ 2 ≠ 0), sub_add_cancel,
    ← Real.rpow_natCast_mul hx.le]
  norm_num

lemma threshold (a : ℝ) :
    IntegrableOn (fun x : ℝ => x ^ 2 * (1 + x ^ 2) ^ (-a - 1))
      (Ioi (0 : ℝ)) ↔ 1 / 2 < a := by
  have hc : Continuous (fun x : ℝ => x ^ 2 * (1 + x ^ 2) ^ (-a - 1)) := by
    exact (continuous_id'.pow 2).mul
      ((continuous_const.add (continuous_id'.pow 2)).rpow_const (by
        intro x
        left
        dsimp
        positivity))
  constructor
  · intro h
    by_contra! ha
    let c := (2 : ℝ) ^ (-(1 / 2 : ℝ) - 1)
    have cp : 0 < c := by unfold c; positivity
    have hi : IntegrableOn (fun x : ℝ => x ^ (-2 * (1 / 2 : ℝ))) (Ioi (1 : ℝ)) := by
      have ht := h.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
      refine (ht.const_mul c⁻¹).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 1 < x at hx
      have xp : 0 < x := by linarith
      rw [Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ cp, ← tail x (1 / 2) xp]
      calc
        _ = x ^ 2 * (2 * x ^ 2) ^ (-(1 / 2 : ℝ) - 1) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg x)]
          unfold c
          ring
        _ ≤ x ^ 2 * (1 + x ^ 2) ^ (-(1 / 2 : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num))
            (sq_nonneg x)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)) (sq_nonneg x)
    have := (integrableOn_Ioi_rpow_iff zero_lt_one).mp hi
    norm_num at this
  · intro ha
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    refine ⟨(hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self, ?_⟩
    have hi := integrableOn_Ioi_rpow_of_lt (show -2 * a < -1 by linarith)
      (zero_lt_one : (0 : ℝ) < 1)
    refine hi.mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have xp : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_of_nonneg (by positivity), ← tail x a xp]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)) (sq_nonneg x)

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_352929.main := by
  have hw (a : ℝ) :
      IntegrableOn (fun x : ℝ => x ^ 2 * ((1 + x ^ 2) ^ (-a / 2) * resonanceProfile x) ^ 2)
        (Ioi (0 : ℝ)) ↔ 1 / 2 < a := by
    convert threshold a using 2
    funext x
    unfold resonanceProfile
    rw [← Real.rpow_add (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    push_cast
    ring_nf
  refine ⟨pde, hw, ?_⟩
  simpa using (hw 0).not.mpr (by norm_num)
