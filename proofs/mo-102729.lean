import OMAStatements.S_mo_102729
import Mathlib
open OMA.S_mo_102729 PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_102729.main := by
  intro N Z
  have h0 : constantCoeff (pointLog N) = 0 := by simp [pointLog]
  have hs := HasSubst.of_constantCoeff_zero' h0
  have hc : coeff 0 (zeta N) = 1 := by
    have := constantCoeff_subst (S := ℚ) hs (exp ℚ)
    simp [show MvPowerSeries.constantCoeff (pointLog N) = 0 from h0, zero_pow_eq] at this
    rw [finsum_eq_single _ 0 fun d hd => if_neg hd] at this
    simp at this
    rw [coeff_zero_eq_constantCoeff]
    exact this
  have hr (n : ℕ) : (n + 1 : ℚ) * coeff (n + 1) (zeta N) =
      ∑ i ∈ Finset.range (n + 1), (N (i + 1) : ℚ) * coeff (n - i) (zeta N) := by
    have h := congrArg (coeff n) (derivative_subst (f := exp ℚ) hs)
    rw [derivative_exp, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i _ * coeff j _)] at h
    rw [mul_comm, ← coeff_derivative, zeta, h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_derivative, pointLog, coeff_mk]
    push_cast
    field_simp
  refine ⟨fun h => h ▸ ⟨hc, hr⟩, fun ⟨h1, hz⟩ => ext fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [h1, hc]
    | succ n => exact mul_left_cancel₀ (by positivity : (n + 1 : ℚ) ≠ 0) ((hz n).trans ((Finset.sum_congr rfl fun i _ => by rw [ih (n - i) (by omega)]).trans (hr n).symm))
