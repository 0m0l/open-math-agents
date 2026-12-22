import OMAStatements.S_oeis_a337950
import Mathlib

open PowerSeries Finset Nat OMA.S_oeis_a337950

theorem OMA.solution : type_of% @OMA.S_oeis_a337950.main := by
  intro A ⟨_, h⟩ n k _
  have t j (d : ¬4 ∣ j) : 5 ∣ coeff j thetaF := by
    rw [thetaF, coeff_mk]
    split_ifs
    · simp_all
    · exact .mul_left (by simpa using (not_even_iff_odd.1 fun ⟨q, c⟩ => d ⟨q ^ 2, by grind⟩).add_dvd_pow_add_pow (4 : ℤ) 1) _
    · simp
  apply Int.modEq_zero_iff_dvd.2
  have d : ¬4 ∣ 4 * n + k := by omega
  generalize 4 * n + k = m at d
  induction' m using Nat.strongRec with m i
  obtain _ | m := m
  · simp at d
  have e : 5 ∣ coeff (m + 1) (thetaF * A) := by simp [h, negXDeriv, (t _ d).mul_left]
  rw [coeff_mul, sum_antidiagonal_succ, dvd_add_left] at e
  · simpa [thetaF] using e
  exact dvd_sum fun p q => by
    simp at q
    exact if c : 4 ∣ p.1 + 1 then (i _ (by omega) (by omega)).mul_left _ else (t _ c).mul_right _
