import OMAReductions.R_oeis_a213525_R1_H2_R1
import Mathlib

-- Credit: @pankajarm
-- https://oeis.org/A213525, statement by Sudharsan Rajendiran.
-- Parent reduction by @thatoneguy006 (#125799).

theorem OMA.solution : OMA.R_oeis_a213525_R1_H2_R1.H3 := by
  rintro n u v w eq ⟨⟨c,hc⟩,ha,hb,hl⟩
  -- The third index c may vanish, giving a signed coordinate of −5.
  have valid (a : ℤ) (h : 0 ≤ a) : -5 ≤ 14*a-5 ∧ 14 ∣ 14*a-5+5 :=
    ⟨by omega, a, by omega⟩
  refine ⟨14*(c+w+v)-5, 14*(c+w)-5, 14*c-5, valid _ (by omega),
    valid _ (by omega), valid _ (by omega), ?_⟩
  rw [show u = 3*c + 2*w + v by omega] at eq
  nlinarith only [eq]
