import OMAStatements.S_mo_203891
import Mathlib

namespace OMA.Aux203891

theorem key (A B : ℝ) (hA : 0 ≤ A) (hB : 0 < B) (hB1 : B ≤ 1) :
    (1 / 9 : ℝ) ≤ (1 + A) ^ 2 * (4 * (B * A) + A ^ 2 + B) / (A ^ 2 + B + A) ^ 2 := by
  have hpos : 0 < (A ^ 2 + B + A) ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  nlinarith [mul_nonneg hA hB.le, pow_nonneg hA 2, pow_nonneg hA 3, pow_nonneg hA 4,
    mul_nonneg (pow_nonneg hA 2) hB.le, mul_nonneg (pow_nonneg hA 3) hB.le,
    mul_nonneg hB.le (sub_nonneg.mpr hB1)]

end OMA.Aux203891

theorem OMA.solution : type_of% @OMA.S_mo_203891.main := by
  intro s t hs ht ht0
  have h1 : deriv (fun w : ℂ => w ^ 2) s = 2 * s := by simp
  have h2 : deriv (fun _ : ℂ => t) s = 0 := by simp
  have h3 : deriv (id : ℂ → ℂ) s = 1 := by simp
  have n1 : ‖s ^ 2 * 0 - t * (2 * s)‖ ^ 2 = 4 * (‖t‖ ^ 2 * ‖s‖ ^ 2) := by
    simp [norm_mul]; ring
  have n2 : ‖s ^ 2 * 1 - s * (2 * s)‖ ^ 2 = (‖s‖ ^ 2) ^ 2 := by
    have : s ^ 2 * 1 - s * (2 * s) = -s ^ 2 := by ring
    rw [this, norm_neg, norm_pow]
  have n3 : ‖t * 1 - s * 0‖ ^ 2 = ‖t‖ ^ 2 := by simp
  unfold OMA.S_mo_203891.stretch
  simp only [h1, h2, h3, id]
  rw [n1, n2, n3, norm_pow]
  exact OMA.Aux203891.key (‖s‖ ^ 2) (‖t‖ ^ 2) (by positivity)
    (by have := norm_pos_iff.mpr ht0; positivity)
    (by have := norm_nonneg t; nlinarith)
