import OMAReductions.R_Erdos789_erdos_789_variants_sq_R2
import Mathlib
open Real Nat

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos789_erdos_789_variants_sq_R2.H1 := by
  rintro ⟨C, N, hC, hb⟩
  have hC0 : (0:ℝ) ≤ C := cast_nonneg _
  have key : ∀ a b : ℕ, a ^ 2 ≤ C ^ 2 * b → (a : ℝ) ≤ C * √ b := by
    intro a b h
    have h' : (a : ℝ) ^ 2 ≤ (C : ℝ) ^ 2 * b := by exact_mod_cast h
    have := le_sqrt_of_sq_le h'
    rwa [sqrt_mul (sq_nonneg _), sqrt_sq hC0] at this
  have key2 : ∀ a b : ℕ, b ≤ C ^ 2 * a ^ 2 → √ b ≤ C * a := by
    intro a b h
    have h' : (b : ℝ) ≤ ((C : ℝ) * a) ^ 2 := by rw [mul_pow]; exact_mod_cast h
    calc √ b ≤ √ (((C : ℝ) * a) ^ 2) := sqrt_le_sqrt h'
      _ = C * a := sqrt_sq (by positivity)
  constructor
  · rw [isBigO_iff]
    refine ⟨C, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    rw [norm_of_nonneg (cast_nonneg _), norm_of_nonneg (sqrt_nonneg _)]
    exact key _ _ (hb n hn).1
  · rw [isBigO_iff]
    refine ⟨C, ?_⟩
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    rw [norm_of_nonneg (cast_nonneg _), norm_of_nonneg (sqrt_nonneg _)]
    exact key2 _ _ (hb n hn).2
