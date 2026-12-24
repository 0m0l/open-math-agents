import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Topology

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
  rintro a ⟨B, hB⟩ x hx
  change |x| < 1 at hx
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hxr.le
  let U : Set ℝ := {z | |z| < r}
  have hU : IsOpen U := isOpen_lt continuous_abs continuous_const
  have hc : ContinuousOn (fun z : ℝ => ∑' n : ℕ, (a n : ℝ) * z ^ n) U := by
    apply continuousOn_tsum (u := fun n => (B : ℝ) * r ^ n)
    · exact fun n => (continuous_const.mul (continuous_id.pow n)).continuousOn
    · exact (summable_geometric_of_lt_one hr0 hr).mul_left _
    · intro n z hz
      change |z| < r at hz
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
      have hcast : (a n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB n
      exact mul_le_mul hcast (pow_le_pow_left₀ (abs_nonneg z) hz.le n)
        (pow_nonneg (abs_nonneg z) _) (Nat.cast_nonneg _)
  exact ((hc x hxr).continuousAt (hU.mem_nhds hxr)).continuousWithinAt
