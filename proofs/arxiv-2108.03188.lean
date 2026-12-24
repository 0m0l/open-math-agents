import OMAStatements.S_arxiv_2108_03188

namespace Fab4AD
open PowerSeries OMA.S_arxiv_2108_03188

variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem ode_unique (c F G : PowerSeries R) (hF : derivative R F = F * c)
    (hG : derivative R G = G * c) (h0 : coeff 0 F = coeff 0 G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact h0
    | succ n =>
      have h1 : coeff (n + 1) F * ((n : R) + 1) = coeff (n + 1) G * ((n : R) + 1) := by
        rw [← coeff_derivative, ← coeff_derivative, hF, hG, coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        have hij2 : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega)]
      have h2 : ((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1)) = 1 := by
        have : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
        rw [this, ← map_mul]
        have h3 : ((n : ℚ) + 1) * (1 / ((n : ℚ) + 1)) = 1 := by
          have : ((n : ℚ) + 1) ≠ 0 := by positivity
          field_simp
        rw [h3, map_one]
      calc coeff (n + 1) F = coeff (n + 1) F * ((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1)) := by
            rw [mul_assoc, h2, mul_one]
        _ = coeff (n + 1) G * ((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1)) := by rw [h1]
        _ = coeff (n + 1) G := by rw [mul_assoc, h2, mul_one]

theorem coeff_zero_E (a : PowerSeries R) (ha : constantCoeff a = 0) :
    coeff 0 ((exp R).subst a) = 1 := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha), finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, ha, zero_pow hd, smul_zero]

theorem deriv_E (a : PowerSeries R) (ha : constantCoeff a = 0) :
    derivative R ((exp R).subst a) = (exp R).subst a * derivative R a := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' ha), derivative_exp]

theorem E_add (a b : PowerSeries R) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
    (exp R).subst (a + b) = (exp R).subst a * (exp R).subst b := by
  have hab : constantCoeff (a + b) = 0 := by rw [map_add, ha, hb, add_zero]
  apply ode_unique (derivative R a + derivative R b)
  · rw [deriv_E _ hab, map_add]
  · rw [Derivation.leibniz, deriv_E _ ha, deriv_E _ hb, smul_eq_mul, smul_eq_mul]
    ring
  · rw [coeff_zero_E _ hab, coeff_mul]
    simp [coeff_zero_E _ ha, coeff_zero_E _ hb]

theorem cc_log (p : ℕ → R) (e : Bool) : constantCoeff (powerSumLog p e) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [powerSumLog]

theorem log_add (p q : ℕ → R) (e : Bool) :
    powerSumLog (p + q) e = powerSumLog p e + powerSumLog q e := by
  ext n
  cases n with
  | zero => simp [powerSumLog]
  | succ k =>
    simp only [powerSumLog, coeff_mk, map_add, Pi.add_apply]
    ring

theorem sym_add (p q : ℕ → R) (e : Bool) :
    symmetricSeries (p + q) e = symmetricSeries p e * symmetricSeries q e := by
  unfold symmetricSeries
  rw [log_add, E_add _ _ (cc_log p e) (cc_log q e)]

end Fab4AD

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_03188.main := by
  intro R _ _ p q n
  constructor
  · rw [Fab4AD.sym_add, PowerSeries.coeff_mul]
  · rw [Fab4AD.sym_add, PowerSeries.coeff_mul]
