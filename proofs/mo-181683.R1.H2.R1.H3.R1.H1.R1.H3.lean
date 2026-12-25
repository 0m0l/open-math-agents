import OMAReductions.R_mo_181683_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-! Integral constraints for the simultaneous Pell branch of MO 181683. -/
-- Credit: @pankajarm

private theorem endpoint (r d k g : ℤ) (hd : 2 ≤ d) (hr : 3*d ≤ r) (_hk : 0 < k)
    (hg : g = r-3*d) (he : d^4-1 = 4*k*r^2*(r-d)) :
    r ∣ g^4-81 ∧ ∃ L : ℤ, L = 432*k+7*r-27*d ∧
      L*(2*r+g)*r^2+324 = g^2*(33*r^2-16*r*g+4*g^2) ∧ 2*r*L < 33*g^2 := by
  have hpos : 0 < r := by omega
  have hgap : 0 ≤ g := by omega
  constructor
  · refine ⟨r^3-12*d*r^2+54*d^2*r-108*d^3+324*k*r*(r-d), ?_⟩
    rw [hg]
    linear_combination 81 * he
  let L := 432*k+7*r-27*d
  have hL : L*(2*r+g)*r^2+324 = g^2*(33*r^2-16*r*g+4*g^2) := by
    dsimp [L]
    rw [hg]
    linear_combination -324 * he
  refine ⟨L, rfl, hL, ?_⟩
  rcases lt_or_ge L 0 with hneg | hnonneg
  · exact lt_of_lt_of_le (mul_neg_of_pos_of_neg (by positivity) hneg) (by positivity)
  apply lt_of_mul_lt_mul_right _ (sq_nonneg r)
  have hcorr : 0 ≤ g^3*(16*r-4*g) :=
    mul_nonneg (by positivity) (by omega)
  linarith only [hL, hcorr, show 0 ≤ L*g*r^2 by positivity]

theorem OMA.solution : OMA.R_mo_181683_R1_H2_R1_H3_R1_H1_R1.H3 :=
  endpoint
