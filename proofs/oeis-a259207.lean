import OMAStatements.S_oeis_a259207
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a259207.main := by
  have h11 : OMA.S_oeis_a259207.step^[11] 5 = 26 := by decide
  have hper : ∀ n : ℕ, 10 < n → OMA.S_oeis_a259207.a n = OMA.S_oeis_a259207.a (n - 10) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    simp only [OMA.S_oeis_a259207.a]
    rw [show m + 11 - 10 = m + 1 by omega, Function.iterate_add_apply, h11,
      Function.iterate_add_apply]
    rfl
  have tab : OMA.S_oeis_a259207.a 0 = 5 ∧ OMA.S_oeis_a259207.a 1 = 26 ∧
      OMA.S_oeis_a259207.a 2 = 13 ∧ OMA.S_oeis_a259207.a 3 = 66 ∧
      OMA.S_oeis_a259207.a 4 = 33 ∧ OMA.S_oeis_a259207.a 5 = 166 ∧
      OMA.S_oeis_a259207.a 6 = 83 ∧ OMA.S_oeis_a259207.a 7 = 416 ∧
      OMA.S_oeis_a259207.a 8 = 208 ∧ OMA.S_oeis_a259207.a 9 = 104 ∧
      OMA.S_oeis_a259207.a 10 = 52 := by decide
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := tab
  refine ⟨hper, ?_⟩
  have hprod : ((1 - X) * (1 + X) * (1 - X + X ^ 2 - X ^ 3 + X ^ 4) *
      (1 + X + X ^ 2 + X ^ 3 + X ^ 4) : PowerSeries ℚ) = 1 - X ^ 10 := by ring
  rw [hprod]
  ext n
  rw [mul_sub, mul_one, map_sub, mul_comm, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  have hnum : ∀ (m : ℕ) [m.AtLeastTwo], (OfNat.ofNat m : PowerSeries ℚ) = C (OfNat.ofNat m) :=
    fun m _ => (map_ofNat C m).symm
  simp only [hnum, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X,
    PowerSeries.coeff_C]
  rcases (show n ≤ 10 ∨ 10 < n by omega) with h | h
  · interval_cases n <;> simp [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10] <;> norm_num
  · rw [if_pos (by omega), PowerSeries.coeff_mk, hper n h, sub_self]
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
      show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, if_false, mul_zero, add_zero]
