import OMAStatements.S_mo_279297
import Mathlib

open Set Real OMA.S_mo_279297

theorem OMA.solution : type_of% @OMA.S_mo_279297.main := by
  let f : ℂ → ℝ := fun z => (Complex.exp z).re
  refine ⟨f, Complex.reCLM.contDiff.comp Complex.contDiff_exp, fun z => ⟨1, one_pos, fun s _ _ => by rw [InnerProductSpace.HarmonicOnNhd.circleAverage_eq fun w _ => ((Complex.differentiable_exp (𝕜 := ℂ)).analyticAt w).harmonicAt_re]⟩, fun h => ?_⟩
  have e : {t : ℝ | (0, 0, 0) + t • ((0, 1, 0) : ℝ × ℝ × ℝ) ∈ graph f} = range fun k : ℤ => (2 * k + 1) * π / 2 := by
    ext t; simp [graph, f, Complex.exp_re, eq_comm (a := (0:ℝ)), cos_eq_zero_iff]; exact exists_congr fun _ => eq_comm
  have := h (0, 0, 0) (0, 1, 0)
  rw [e, frontier, MeasureTheory.Measure.interior_eq_empty_of_null (μ := MeasureTheory.volume) ((countable_range _).measure_zero _), sdiff_empty] at this
  exact infinite_range_of_injective (fun a b h => by field_simp at h; exact_mod_cast (by linarith : (a:ℝ) = b)) (this.subset subset_closure)
