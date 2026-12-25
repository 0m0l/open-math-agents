import OMAReductions.R_oeis_a267970_R2_H1_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.

theorem OMA.solution : OMA.R_oeis_a267970_R2_H1_R1.H1 := by
  intro x hx
  suffices (5*x+1)^10 * (x-2) + (5*x+1)^10 * 2 ≤ (5*x)^10 * x + (5*x+1)^10 * 2 from
    Nat.add_le_add_iff_right.mp this
  rw [← Nat.mul_add, Nat.sub_add_cancel hx.le]
  have h : (5*x+1)^10 * x + (2*x^0 + 99*x^1 + 2200*x^2 + 28875*x^3 + 247500*x^4 + 1443750*x^5 + 5775000*x^6 + 15468750*x^7 + 25781250*x^8 + 21484375*x^9) =
      (5*x)^10 * x + (5*x+1)^10 * 2 := by ring
  rw [← h]
  exact Nat.le_add_right _ _
