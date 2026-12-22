import OMAStatements.S_mo_327206
import Mathlib

/-!
Take h = 2 f - 1, integrable since f is in L² of a finite measure. For g in S the function
f h - g h is a.e. nonnegative (it equals g where f = 0 and 1 - g where f = 1), and it vanishes
a.e. only when g = f a.e. Hence its integral is positive when g ≠ f.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_327206.main := by
  intro X _ μ _ S f _ hS hf
  have hfi : Integrable (fun x => f x) μ := (Lp.memLp f).integrable one_le_two
  have hhi : Integrable (fun x => 2 * f x - 1) μ := (hfi.const_mul 2).sub (integrable_const 1)
  refine ⟨fun x => 2 * f x - 1, hhi, ?_⟩
  intro g hg hgf
  have hgb := hS g hg
  have hgi : Integrable (fun x => g x * (2 * f x - 1)) μ := by
    refine hhi.bdd_mul (c := 1) (Lp.aestronglyMeasurable g) ?_
    filter_upwards [hgb] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hfhi : Integrable (fun x => f x * (2 * f x - 1)) μ := by
    refine hhi.bdd_mul (c := 1) (Lp.aestronglyMeasurable f) ?_
    filter_upwards [hf] with x hx
    rcases hx with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hnn : ∀ᵐ x ∂μ, 0 ≤ f x * (2 * f x - 1) - g x * (2 * f x - 1) := by
    filter_upwards [hgb, hf] with x hx hfx
    rcases hfx with h0 | h1
    · rw [h0]; linarith [hx.1]
    · rw [h1]; linarith [hx.2]
  have hpos : 0 < ∫ x, (f x * (2 * f x - 1) - g x * (2 * f x - 1)) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn (hfhi.sub hgi)]
    refine pos_iff_ne_zero.2 (fun h0 => hgf ?_)
    have hz : ∀ᵐ x ∂μ, f x * (2 * f x - 1) - g x * (2 * f x - 1) = 0 := ae_iff.2 h0
    apply Lp.ext
    filter_upwards [hz, hf] with x hx hfx
    rcases hfx with h0 | h1
    · rw [h0] at hx ⊢
      linear_combination hx
    · rw [h1] at hx ⊢
      linear_combination -hx
  rw [integral_sub hfhi hgi] at hpos
  linarith
