import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
H1 is the exact natural-floor criterion for a nonnegative real upper bound.
H2 retains the cofinal-in-k density bound at powers of three, with the
natural floor of the same expression. Main proves its nonnegativity and
uses H1. The positive constant, k witness and eventual quantifier are
preserved, including the logarithmic denominator. The density core remains
open. Original rounding proof of weed1231 from PR 99840 reused with credit.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1
open Erdos142 Filter Real

def H1 : Prop :=
  ∀ (n : ℕ) (x : ℝ), 0 ≤ x → ((n : ℝ) ≤ x ↔ n ≤ ⌊x⌋₊)

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    r k (3 ^ m) ≤ ⌊C * (3 : ℝ) ^ m / ((m : ℝ) * log (m : ℝ) ^ 2)⌋₊

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro rounding core K
  obtain ⟨k, hk, C, hC, hb⟩ := core K
  refine ⟨k, hk, C, hC, ?_⟩
  filter_upwards [hb] with m hm
  have hx : 0 ≤ C * (3 : ℝ) ^ m / ((m : ℝ) * log (m : ℝ) ^ 2) :=
    div_nonneg (mul_nonneg hC.le (pow_nonneg (by norm_num) m))
      (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _))
  exact (rounding (r k (3 ^ m)) _ hx).mpr hm

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1_H2_R1_H2_R1
