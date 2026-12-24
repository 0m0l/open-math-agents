import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1
import Mathlib.Tactic

/-! The numerical bound for the common-neighbor count. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H1_R1.H1 := by
  intro n a D hn hd hcs hsmall hlarge
  have hnpos : 0 < n := by omega
  have hapos : 0 < a := by nlinarith only [hd, sq_nonneg n]
  by_cases h28 : n < 28
  · have hprod := mul_le_mul_of_nonneg_left (hsmall h28) hnpos.le
    have hale : a ≤ n := by
      apply le_of_mul_le_mul_right _ hapos
      nlinarith only [hprod, hcs]
    have hgrowth := mul_pos hnpos (show 0 < 467 * n - 2500 by omega)
    nlinarith only [hd, hgrowth, hale]
  · have h28' : 28 ≤ n := by omega
    have hD : 467 * n * a < 2500 * D := by
      apply lt_of_mul_lt_mul_left _ hnpos.le
      have hmul := mul_lt_mul_of_pos_right hd hapos
      nlinarith only [hmul, hcs]
    have hforce : (15576 * n - 70000) * a < 2500 * n ^ 2 * (n - 1) := by
      nlinarith only [hD, hlarge h28']
    have hmult := mul_lt_mul_of_pos_left hd (show 0 < 15576 * n - 70000 by omega)
    have hneg : n ^ 2 * (1023992 * n - 26440000) < 0 := by
      nlinarith only [hmult, hforce]
    have hnonneg : 0 ≤ n ^ 2 * (1023992 * n - 26440000) :=
      mul_nonneg (sq_nonneg n) (by omega)
    omega
