import OMAStatements.S_mo_360297
import Mathlib

open OMA.S_mo_360297

namespace OMA.X_mo_360297

private theorem two_point_numerator : ∀ g : Fin (2 ^ 1) → Bool, walshNumerator g = 2 := by
  decide +kernel

private theorem two_point_norm (g : Fin (2 ^ 1) → Bool) : walshNorm g = 1 := by
  unfold walshNorm
  rw [two_point_numerator]
  norm_num

end OMA.X_mo_360297

open OMA.X_mo_360297 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360297.main) := by
  rintro ⟨c, hc, h⟩
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by nlinarith
  have hε : (1 : ℝ) / 4 ≤ 1 - 1 / Real.sqrt 2 := by
    have hdiv : 1 / Real.sqrt 2 ≤ (3 : ℝ) / 4 := by
      apply (div_le_iff₀ hs).mpr
      linarith
    linarith
  obtain ⟨g, _, hgain⟩ := h 1 (fun _ => false) (1 / Real.sqrt 2) (1 / 4)
    (by rw [two_point_norm]; norm_num) (by norm_num) (by simpa using hε)
  simp only [two_point_norm] at hgain
  norm_num at hgain
  have hpos : 0 < c * (1 / 4) * Real.sqrt 2 := by positivity
  linarith
