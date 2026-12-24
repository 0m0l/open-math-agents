import OMAReductions.R_oeis_a401168_R1_H2_R2
import Mathlib

-- Step oeis-a401168.R1.H2.R2.H1: With r = sqrt(q^2-1) and s = (q+1)/r, log s <= sinh(log s) gives log((q+1)/(q-1)) <= 2/r, hence z r < m; then 0 <= z - m/q < 1/(2 q^2) and Legendre's theorem in Mathlib gives a convergent.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_oeis_a401168_R1_H2_R2.H1 := by
  show ∀ q m : ℕ, 9 ≤ q → let z := Real.log (2+√3)/2; 2 + √3 < (((q:ℝ)+1)/(q-1))^m → (m:ℝ) ≤ z*q → z*√((q:ℝ)^2-1) < (m:ℝ) ∧ ∃ j : ℕ, (m:ℚ)/q = z.convergent j
  intro q m hq z h1 h2
  have hz : z = Real.log (2+√3)/2 := rfl
  clear_value z
  have hq' : (9:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have hqpos : (0:ℝ) < (q:ℝ) := by linarith
  have hq1 : (0:ℝ) < (q:ℝ) - 1 := by linarith
  have hq2 : (0:ℝ) < (q:ℝ) + 1 := by linarith
  have hr0 : (0:ℝ) < (q:ℝ)^2 - 1 := by nlinarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = √((q:ℝ)^2 - 1) := ⟨_, rfl⟩
  rw [← hr]
  have hrpos : 0 < r := by
    rw [hr]
    exact Real.sqrt_pos.mpr hr0
  have hrsq : r^2 = (q:ℝ)^2 - 1 := by
    rw [hr]
    exact Real.sq_sqrt hr0.le
  have hrle : r ≤ (q:ℝ) := by
    rw [hr, Real.sqrt_le_left hqpos.le]
    linarith
  have hrge : (q:ℝ) - 1 ≤ r := by
    rw [hr, Real.le_sqrt' hq1]
    nlinarith
  have hspos : 0 < ((q:ℝ)+1)/r := div_pos hq2 hrpos
  have hs1 : 1 ≤ ((q:ℝ)+1)/r := by
    rw [le_div_iff₀ hrpos]
    linarith
  have hlogs : Real.log (((q:ℝ)+1)/r) ≤ (((q:ℝ)+1)/r - (((q:ℝ)+1)/r)⁻¹)/2 := by
    rw [← Real.sinh_log hspos]
    exact Real.self_le_sinh_iff.mpr (Real.log_nonneg hs1)
  have hsq : (((q:ℝ)+1)/r)^2 = ((q:ℝ)+1)/((q:ℝ)-1) := by
    rw [div_pow, hrsq, div_eq_div_iff hr0.ne' hq1.ne']
    ring
  have hinv : ((q:ℝ)+1)/r - (((q:ℝ)+1)/r)⁻¹ = 2/r := by
    rw [inv_div, div_sub_div _ _ hrpos.ne' hq2.ne', div_eq_div_iff (mul_ne_zero hrpos.ne' hq2.ne') hrpos.ne']
    linear_combination (-r) * hrsq
  have e2 : Real.log ((((q:ℝ)+1)/r)^2) = 2 * Real.log (((q:ℝ)+1)/r) := by
    exact_mod_cast Real.log_pow (((q:ℝ)+1)/r) 2
  rw [hsq] at e2
  rw [hinv] at hlogs
  have hlogy : Real.log (((q:ℝ)+1)/((q:ℝ)-1)) ≤ 2/r := by
    rw [e2]
    linarith
  have h3 : Real.log (2+√3) < (m:ℝ) * Real.log (((q:ℝ)+1)/((q:ℝ)-1)) := by
    have h := Real.log_lt_log (by positivity) h1
    rwa [Real.log_pow] at h
  have h4 : (m:ℝ) * Real.log (((q:ℝ)+1)/((q:ℝ)-1)) ≤ (m:ℝ) * (2/r) :=
    mul_le_mul_of_nonneg_left hlogy (Nat.cast_nonneg m)
  have h6 : Real.log (2+√3) < 2 * (m:ℝ) / r := by
    have h := lt_of_lt_of_le h3 h4
    rwa [show (m:ℝ) * (2/r) = 2 * (m:ℝ) / r by ring] at h
  have h9 : Real.log (2+√3) * r < 2 * (m:ℝ) := (lt_div_iff₀ hrpos).mp h6
  have h5 : z * r < (m:ℝ) := by
    rw [hz]
    linarith
  refine ⟨h5, ?_⟩
  have hzle : z ≤ 3/4 := by
    have hs3 : √(3:ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hl4 : Real.log (2+√3) ≤ Real.log 4 := Real.log_le_log (by positivity) (by linarith)
    have hl2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hl3 := Real.log_two_lt_d9
    rw [hz]
    linarith
  have hqz : 2 * ((q:ℝ) * z) ≤ (q:ℝ) + r := by
    have h := mul_le_mul_of_nonneg_left hzle hqpos.le
    linarith
  have hw : 2 * (q:ℝ) * (z * ((q:ℝ) - r)) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hqz (sub_nonneg.mpr hrle)
    nlinarith [h, hrsq]
  have hB : 2 * (q:ℝ) * (z * (q:ℝ) - (m:ℝ)) < 1 := by
    have h := mul_lt_mul_of_pos_left h5 hqpos
    nlinarith [h, hw]
  have hdvd : ((m:ℚ)/(q:ℚ)).den ∣ q := by
    have hd := Rat.den_dvd (m:ℤ) (q:ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at hd
    exact Int.natCast_dvd_natCast.mp hd
  have hdle : (((m:ℚ)/(q:ℚ)).den : ℝ) ≤ (q:ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by omega) hdvd
  have hdpos : (0:ℝ) < (((m:ℚ)/(q:ℚ)).den : ℝ) := by
    exact_mod_cast Rat.den_pos ((m:ℚ)/(q:ℚ))
  have hcast : (((m:ℚ)/(q:ℚ) : ℚ) : ℝ) = (m:ℝ)/(q:ℝ) := by
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  apply Real.exists_rat_eq_convergent
  rw [hcast]
  have hnn : 0 ≤ z - (m:ℝ)/(q:ℝ) := by
    rw [sub_nonneg, div_le_iff₀ hqpos]
    exact h2
  rw [abs_of_nonneg hnn]
  have hA : z - (m:ℝ)/(q:ℝ) < 1/(2*(q:ℝ)^2) := by
    rw [lt_div_iff₀ (mul_pos two_pos (pow_pos hqpos 2))]
    have e : (z - (m:ℝ)/(q:ℝ)) * (2*(q:ℝ)^2) = 2 * (q:ℝ) * (z * (q:ℝ) - (m:ℝ)/(q:ℝ) * (q:ℝ)) := by ring
    rw [e, div_mul_cancel₀ _ hqpos.ne']
    exact hB
  refine lt_of_lt_of_le hA (one_div_le_one_div_of_le (mul_pos two_pos (pow_pos hdpos 2)) ?_)
  nlinarith [mul_le_mul hdle hdle hdpos.le hqpos.le]
