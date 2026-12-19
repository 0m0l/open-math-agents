import OMAStatements.S_oeis_a370382
import Mathlib

namespace A

open PowerSeries OMA.S_oeis_a370382

noncomputable def E (n : ℕ) : ℚ⟦X⟧ := mk fun q => (R n q : ℚ) / q.factorial

noncomputable def F (n : ℕ) : ℚ⟦X⟧ := E n + X * (E n * exp ℚ)

theorem hx : exp ℚ = mk fun k => (1 : ℚ) / k.factorial := by ext; simp [coeff_exp]

theorem fE (n : ℕ) : E (n + 1) = derivative ℚ (F n) := by
  ext q
  have hm : coeff q (E n * exp ℚ) =
      (∑ k ∈ Finset.range (q + 1), (q.choose k : ℚ) * R n k * 1) / q.factorial := by
    rw [hx, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [coeff_mk, E]
    rw [Nat.cast_choose ℚ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    field_simp
  rw [F, coeff_derivative, map_add, coeff_succ_X_mul, hm]
  simp only [E, coeff_mk, R]
  push_cast
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  try ring

theorem cc {a : ℚ⟦X⟧} (ha : constantCoeff a = 0) (f : ℚ⟦X⟧) :
    constantCoeff (f.subst a : ℚ⟦X⟧) = constantCoeff f := by
  have h0 := constantCoeff_subst_eq_zero ha (f - constantCoeff f • 1) (by
    simp only [← coeff_zero_eq_constantCoeff_apply]; simp)
  rw [← coe_substAlgHom (HasSubst.of_constantCoeff_zero' ha), map_sub, map_smul, map_one] at h0
  simp only [coe_substAlgHom, map_sub, sub_eq_zero] at h0
  simp at h0
  exact h0

theorem solve : type_of% @main := by
  intro B hB hO n
  obtain ⟨φ, hφ⟩ : ∃ φ : ℚ⟦X⟧, φ = logOf B := ⟨_, rfl⟩
  rw [← hφ] at hO
  have h0 : constantCoeff φ = 0 := hφ ▸ constantCoeff_logOf hB
  have hA := HasSubst.of_constantCoeff_zero' h0
  have hA1 : HasSubst (B - 1) := HasSubst.of_constantCoeff_zero' (by simp [hB])
  have hd : derivative ℚ φ * B = derivative ℚ B := by
    have h2 : (1 + X) * (mk fun n => (-1 : ℚ) ^ n) = 1 := by
      ext (_ | m)
      · simp
      · rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_one,
          if_neg (Nat.succ_ne_zero m), pow_succ]
        ring
    have h3 := congrArg (substAlgHom (R := ℚ) hA1) h2
    simp only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] at h3
    rw [hφ, logOf_eq, derivative_subst hA1, deriv_log, map_sub, Derivation.map_one_eq_zero,
      sub_zero, show (mk fun n => algebraMap ℚ ℚ ((-1 : ℚ) ^ n)) = mk fun n => (-1 : ℚ) ^ n from rfl]
    linear_combination (derivative ℚ B) * h3
  have hd2 : derivative ℚ φ = 1 + B * φ :=
    mul_right_cancel₀ (show B ≠ 0 from fun h => by simp [h] at hB) (by rw [hd, hO]; ring)
  have hG : ((exp ℚ).subst φ : ℚ⟦X⟧) = B := by
    have hBi : B * B⁻¹ = 1 := PowerSeries.mul_inv_cancel B (by simp [hB])
    have hQ : (exp ℚ).subst φ * B⁻¹ = 1 := by
      apply derivative.ext
      · rw [Derivation.leibniz, derivative_inv', derivative_subst hA, derivative_exp, ← hd,
          Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul]
        linear_combination (-((exp ℚ).subst φ * B⁻¹ * derivative ℚ φ)) * hBi
      · simp [constantCoeff_inv, cc h0, hB]
    linear_combination (-(exp ℚ).subst φ) * hBi + B * hQ
  have hF : ∀ m, ((F m).subst φ : ℚ⟦X⟧) = (E m).subst φ + φ * ((E m).subst φ * B) := by
    intro m
    rw [F, ← coe_substAlgHom (R := ℚ) hA, map_add, map_mul, map_mul, substAlgHom_X,
      coe_substAlgHom, hG]
  have hD : ∀ m, ((F m).subst φ : ℚ⟦X⟧) = (derivative ℚ)^[m + 1] B := by
    intro m
    induction m with
    | zero =>
      rw [hF 0, show E 0 = exp ℚ by rw [hx]; ext; simp [E, R], hG, zero_add,
        Function.iterate_one, hO]
      ring
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih, derivative_subst hA, ← fE k, hF, hd2]
      ring
  have h1 := congrArg constantCoeff (hD n)
  rw [cc h0, constantCoeff_iterate_derivative] at h1
  rw [← h1, F, map_add, map_mul, constantCoeff_X, zero_mul, add_zero,
    ← coeff_zero_eq_constantCoeff_apply, E, coeff_mk]
  simp

end A

theorem OMA.solution : type_of% @OMA.S_oeis_a370382.main := A.solve
