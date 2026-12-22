import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1

open Filter

/-!
Real-variable bounds for Erdős 142 glue steps. For `A > 1` and `c > 0` the function
`u ↦ -c u^A + 2u` is bounded above on `[0, ∞)`: past `T = (2/c)^(1/(A-1))` one has
`c u^A ≥ 2u`, and below `T` the expression is at most `2u ≤ 2T`.
-/

namespace OMA.GK4E142R

theorem core {A c : ℝ} (hA : 1 < A) (hc : 0 < c) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ u : ℝ, 0 ≤ u → -c * u ^ A + 2 * u ≤ 2 * T := by
  have hA1 : 0 < A - 1 := sub_pos.mpr hA
  refine ⟨(2 / c) ^ (A - 1)⁻¹, (Real.rpow_pos_of_pos (by positivity) _).le, fun u hu => ?_⟩
  have hT0 : 0 < (2 / c) ^ (A - 1)⁻¹ := Real.rpow_pos_of_pos (by positivity) _
  rcases le_or_gt u ((2 / c) ^ (A - 1)⁻¹) with h | h
  · have : 0 ≤ c * u ^ A := mul_nonneg hc.le (Real.rpow_nonneg hu _)
    linarith
  · have hu0 : 0 < u := hT0.trans h
    have h1 : u ^ A = u * u ^ (A - 1) := by
      have := Real.rpow_add hu0 1 (A - 1)
      rw [Real.rpow_one, show (1 : ℝ) + (A - 1) = A by ring] at this
      exact this
    have h3 : ((2 / c) ^ (A - 1)⁻¹) ^ (A - 1) = 2 / c :=
      Real.rpow_inv_rpow (by positivity) hA1.ne'
    have h2 : 2 / c ≤ u ^ (A - 1) := by
      rw [← h3]
      exact Real.rpow_le_rpow hT0.le h.le hA1.le
    have h2' : 2 ≤ u ^ (A - 1) * c := (div_le_iff₀ hc).mp h2
    have h5 : u * 2 ≤ u * (u ^ (A - 1) * c) := mul_le_mul_of_nonneg_left h2' hu0.le
    have h6 : c * u ^ A = u * (u ^ (A - 1) * c) := by rw [h1]; ring
    linarith

theorem gen {A c T : ℝ} (hcore : ∀ u : ℝ, 0 ≤ u → -c * u ^ A + 2 * u ≤ 2 * T)
    (y : ℝ) (hy : 1 ≤ y) :
    Real.exp (-c * Real.log y ^ A) * y ^ (2 : ℝ) ≤ Real.exp (2 * T) := by
  have hypos : 0 < y := by linarith
  have ht : 0 ≤ Real.log y := Real.log_nonneg hy
  rw [Real.rpow_def_of_pos hypos, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := hcore _ ht
  linarith

end OMA.GK4E142R

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H1_R1_H4_R1.H1 := by
  intro A c hA hc
  obtain ⟨T, -, hcore⟩ := OMA.GK4E142R.core hA hc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log 2 ^ (2 : ℝ) := Real.rpow_pos_of_pos hl2 _
  refine ⟨Real.exp (2 * T) / Real.log 2 ^ (2 : ℝ), div_pos (Real.exp_pos _) hL,
    fun j hj => ?_⟩
  have hy : Real.log ((2 ^ (2 ^ j) : ℕ) : ℝ) = ((2 ^ j : ℕ) : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hj4 : (4 : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by
    have : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    exact_mod_cast this
  have hy1 : 1 ≤ ((2 ^ j : ℕ) : ℝ) * Real.log 2 := by
    have := Real.log_two_gt_d9
    nlinarith
  have hb := OMA.GK4E142R.gen hcore (((2 ^ j : ℕ) : ℝ) * Real.log 2) hy1
  rw [hy]
  have e : ((2 ^ j : ℕ) : ℝ) ^ (2 : ℝ) =
      (((2 ^ j : ℕ) : ℝ) * Real.log 2) ^ (2 : ℝ) / Real.log 2 ^ (2 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hl2.le, mul_div_assoc, div_self hL.ne', mul_one]
  rw [e]
  calc Real.exp (-c * Real.log (((2 ^ j : ℕ) : ℝ) * Real.log 2) ^ A) *
        ((((2 ^ j : ℕ) : ℝ) * Real.log 2) ^ (2 : ℝ) / Real.log 2 ^ (2 : ℝ))
      = (Real.exp (-c * Real.log (((2 ^ j : ℕ) : ℝ) * Real.log 2) ^ A) *
        (((2 ^ j : ℕ) : ℝ) * Real.log 2) ^ (2 : ℝ)) / Real.log 2 ^ (2 : ℝ) := by ring
    _ ≤ Real.exp (2 * T) / Real.log 2 ^ (2 : ℝ) := by gcongr
