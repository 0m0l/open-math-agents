import OMAReductions.R_oeis_a282933_R1_H2_R1
import Mathlib

-- Credit: @pankajarm

/-- Integral parametrization is also necessary if the first coordinate is positive.
The second coordinate may have either sign. -/
private theorem conic_parameters {y z : ℤ} (hy : 0 < y)
    (h : IsSquare (8*y^2 - 8*y*z + 9*z^2)) :
    ∃ a b d : ℤ, 0 < d ∧ d*y = 6*a*b + 8*b^2 ∧ d*z = 8*b^2 - a^2 := by
  obtain ⟨v, hv⟩ := h
  let u := |v|
  have hu : 0 ≤ u := abs_nonneg v
  have he : u^2 = 8*y^2 - 8*y*z + 9*z^2 := by
    rw [hv, ← sq, show u = |v| from rfl, sq_abs]
  have hg : (9*z-4*y)^2 < (3*u)^2 := by
    nlinarith [sq_pos_of_pos hy]
  have ht : 9*z - 4*y < 3*u := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ (9*z-4*y) + 3*u by omega)]
  refine ⟨u - 3*z, y, 6*(u - 3*z) + 8*y, by omega, by ring, ?_⟩
  linear_combination he

/-- Clear denominators first. Divisibility of the squared numerator by the
squared denominator makes the resulting square root integral. -/
theorem OMA.solution : OMA.R_oeis_a282933_R1_H2_R1.H2 := by
  intro y z hpos
  refine ⟨conic_parameters hpos, ?_⟩
  rintro ⟨a,b,d,hd,hy,hz⟩
  have h : d^2 * (8*y^2 - 8*y*z + 9*z^2) = (3*a^2 + 8*a*b + 24*b^2)^2 := by
    calc
      _ = 8*(d*y)^2 - 8*(d*y)*(d*z) + 9*(d*z)^2 := by ring
      _ = _ := by rw [hy, hz]; ring
  have hdiv : d ∣ 3*a^2 + 8*a*b + 24*b^2 :=
    (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨_, h.symm⟩
  obtain ⟨c, hc⟩ := hdiv
  rw [hc, mul_pow] at h
  exact ⟨c, by rw [← sq]; exact mul_left_cancel₀ (pow_ne_zero 2 hd.ne') h⟩
