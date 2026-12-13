import OMAStatements.S_mo_202645
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx
  push Not
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  set v := padicValInt 2 x with hv
  have hdvd : (2 : ℤ) ^ v ∣ x := by
    have := padicValInt_dvd (p := 2) x
    simpa [hv] using this
  have hle : (2 : ℤ) ^ v ≤ |x| := Int.le_of_dvd (abs_pos.2 hx) ((dvd_abs _ _).2 hdvd)
  have hleQ : (2 : ℚ) ^ v ≤ |(x : ℚ)| := by exact_mod_cast hle
  rw [padicNorm.eq_zpow_of_nonzero hxq, padicValRat.of_int, ← hv]
  have h2 : (0 : ℚ) < 2 ^ v := by positivity
  have e : ((2 : ℕ) : ℚ) ^ (-(v : ℤ)) = 1 / (2 : ℚ) ^ v := by
    rw [zpow_neg, zpow_natCast]; push_cast; ring
  rw [e, mul_one_div, le_div_iff₀ h2, one_mul]
  exact hleQ
