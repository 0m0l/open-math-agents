import OMAReductions.R_mo_181683_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Integral constraints for the simultaneous Pell branch of MO 181683. -/
-- Credit: @pankajarm

private theorem pellExtract (s k w y x z : ℤ) (hs : 4 ≤ s) (hy : y = w+s-k)
    (hlo : 2*s+4 ≤ y) (_hhi : y ≤ 3*s) (hsum : 2*(x+z) = y^2)
    (hx : x^2 = 1+s*k*y^2) (hz : z^2 = 1+s*w*y^2) :
    ∃ r d : ℤ, 2*r = y ∧ r = s+d ∧ x = d^2 ∧ d^4-1 = 4*k*r^2*(r-d) := by
  have hy0 : y ≠ 0 := by omega
  obtain ⟨r, hr⟩ : Even y := by
    rw [Int.even_iff]
    by_contra hn
    have ho : Odd y := by rw [Int.odd_iff]; omega
    obtain ⟨q, hq⟩ := (Int.odd_pow' (by decide : 2 ≠ 0)).mpr ho
    omega
  have hdif : z-x = 2*s*(w-k) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hy0)
    linear_combination 2*hz - 2*hx - (z-x)*hsum
  rw [hr] at hy hsum hx
  have he : x = (r-s)^2 := by
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    linear_combination hsum - 2*hdif + 4*s*hy
  refine ⟨r, r-s, by rw [hr, two_mul], by ring, he, ?_⟩
  rw [he] at hx
  linear_combination hx

theorem OMA.solution : OMA.R_mo_181683_R1_H2_R1_H3_R1_H1_R1.H1 :=
  pellExtract
