import OMAStatements.S_arxiv_2308_09652

open OMA.S_arxiv_2308_09652
open PowerSeries

namespace OMA.P_arxiv_2308_09652

lemma rhs_eq : rhsTimesZsq =
    bernoulliPowerSeries ℚ - X * derivative ℚ (bernoulliPowerSeries ℚ) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [rhsTimesZsq, bernoulliPowerSeries, coeff_zero_X_mul, bernoulli_zero]
  | succ n =>
    rw [map_sub, coeff_succ_X_mul, coeff_derivative]
    simp only [rhsTimesZsq, bernoulliPowerSeries, coeff_mk, Algebra.algebraMap_self,
      RingHom.id_apply]
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [Nat.succ_ne_zero, Nat.succ_succ_ne_one, if_false,
        Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
      rw [Nat.factorial_succ (n + 1), Nat.factorial_succ n]
      push_cast
      have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      have hn' : (n : ℚ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      <;> ring

end OMA.P_arxiv_2308_09652

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_09652.main := by
  let B := bernoulliPowerSeries ℚ
  let E := exp ℚ
  let D := derivative ℚ
  have h : B * (E - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have h' : (E - 1) * D B + B * E = 1 := by
    have hd := congrArg (derivative ℚ) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
    simp only [Derivation.leibniz, map_sub, derivative_exp, derivative_one,
      sub_zero, derivative_X, smul_eq_mul] at hd
    simpa [B, E, D, add_comm] using hd
  have h'' : (E - 1) * D B = 1 - B * E := eq_sub_of_add_eq h'
  change X ^ 2 * E = (1 - E) ^ 2 * rhsTimesZsq
  rw [OMA.P_arxiv_2308_09652.rhs_eq]
  change X ^ 2 * E = (1 - E) ^ 2 * (B - X * D B)
  symm
  calc
    (1 - E) ^ 2 * (B - X * D B) =
        (E - 1) * (B * (E - 1)) - X * (E - 1) * ((E - 1) * D B) := by ring
    _ = (E - 1) * X - X * (E - 1) * (1 - B * E) := by rw [h, h'']
    _ = X * (B * (E - 1)) * E := by ring
    _ = X ^ 2 * E := by rw [h]; ring
