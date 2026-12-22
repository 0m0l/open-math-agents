import OMAStatements.S_mo_316313
import Mathlib

/-!
(→) If Q * S = P with Q 0 ≠ 0, then for n beyond deg P and deg Q the n-th coefficient of Q * S is
q_0 row n + ∑_{i<d} q_{i+1} row (n-(i+1)) = 0, which is the recurrence with c i = -q_0⁻¹ q_{i+1}.
(←) For Q = 1 - ∑ c i X^(i+1), the coefficients of Q * S vanish from N on, so Q * S is its own
truncation at N, a polynomial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316313.main := by
  intro K _ row
  constructor
  · rintro ⟨P, Q, hq0, hQS⟩
    refine ⟨Q.natDegree, max (P.natDegree + 1) Q.natDegree,
      fun i => -(Q.coeff 0)⁻¹ * Q.coeff (i + 1), le_max_right _ _, ?_⟩
    intro n hn
    have hn' := le_of_max_le_left hn
    have hn'' := le_of_max_le_right hn
    have h1 : PowerSeries.coeff n ((Q : PowerSeries (RatFunc K)) * OMA.S_mo_316313.series row)
        = 0 := by
      rw [hQS, Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : PowerSeries.coeff n ((Q : PowerSeries (RatFunc K)) * OMA.S_mo_316313.series row)
        = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * row (n - i) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [Polynomial.coeff_coe, OMA.S_mo_316313.series, PowerSeries.coeff_mk]
      symm
      apply Finset.sum_subset
      · intro i hi
        simp only [Finset.mem_range] at hi ⊢
        omega
      · intro i hi hi'
        simp only [Finset.mem_range] at hi hi'
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    rw [h1, Finset.sum_range_succ', Nat.sub_zero] at h2
    have h3 : row n = -(Q.coeff 0)⁻¹ *
        ∑ i ∈ Finset.range Q.natDegree, Q.coeff (i + 1) * row (n - (i + 1)) := by
      linear_combination (-(Q.coeff 0)⁻¹) * h2 - row n * inv_mul_cancel₀ hq0
    rw [h3, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rintro ⟨d, N, c, hdN, hrec⟩
    let Qp : Polynomial (RatFunc K) :=
      1 - ∑ i ∈ Finset.range d, Polynomial.C (c i) * Polynomial.X ^ (i + 1)
    have hQ : (Qp : PowerSeries (RatFunc K)) =
        1 - ∑ i ∈ Finset.range d, PowerSeries.C (c i) * PowerSeries.X ^ (i + 1) := by
      change Polynomial.coeToPowerSeries.ringHom Qp = _
      simp only [Qp, map_sub, map_one, map_sum, map_mul, map_pow,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    refine ⟨PowerSeries.trunc N ((Qp : PowerSeries (RatFunc K)) * OMA.S_mo_316313.series row),
      Qp, ?_, ?_⟩
    · rw [← Polynomial.coeff_coe, hQ]
      simp
    · ext n
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with h
      · rfl
      · rw [hQ, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
        simp only [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
          OMA.S_mo_316313.series, PowerSeries.coeff_mk]
        rw [hrec n (by omega), sub_eq_zero]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [if_pos (by omega)]
