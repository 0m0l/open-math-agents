import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-! Cancel the surviving remainder edges and apply the square of the difference of the deficits. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x y m t q s e d hx hy hde hml hcut
  dsimp only
  zify [hde, hml] at hx hy hcut ⊢
  have hxy : (0 : ℤ) < (x : ℤ)*y := mul_pos hx hy
  have hl : (0 : ℤ) < (x : ℤ)+y := add_pos hx hy
  have hexact : (t : ℤ)*m^2*(x+y)+x*y*(m*(s+d)) ≤ x*y*(m*e+((x : ℤ)+y-m)*q) := by
    nlinarith only [hcut]
  refine ⟨hexact, ?_⟩
  have hscaled := mul_le_mul_of_nonneg_right hexact (le_of_lt hl)
  have hvariance := mul_nonneg (sq_nonneg ((x : ℤ)-y)) (show 0 ≤ (t : ℤ)*m^2 by positivity)
  apply le_of_mul_le_mul_left _ hxy
  nlinarith only [hscaled, hvariance]
