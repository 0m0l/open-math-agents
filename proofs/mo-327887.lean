import OMAStatements.S_mo_327887
import Mathlib

open OMA.S_mo_327887

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro h
  have hb : DifferentiableAt ℝ (fun y : ℝ => 1 + y) 1 := by fun_prop
  have hc : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1 + y| / 4)) 1 := by
    have habs := hb.abs (by norm_num : (1:ℝ) + 1 ≠ 0)
    fun_prop
  have hd : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1-y|/4)) 1 := by
    have hx := h.sub hc
    convert hx using 1 <;> ext y <;> simp [displayed]
  have he := hd.log (Real.exp_ne_zero _)
  have hf : DifferentiableAt ℝ (fun y : ℝ => |1-y|) 1 := by
    convert he.mul_const (-4) using 1 <;> ext y <;> simp <;> ring
  have hg : DifferentiableAt ℝ (fun y : ℝ => 1-y) 0 := by fun_prop
  have hh : DifferentiableAt ℝ ((fun y : ℝ => |1-y|) ∘ (fun x : ℝ => 1-x)) 0 :=
    DifferentiableAt.comp 0 (by simpa using hf) hg
  apply not_differentiableAt_abs_zero
  simpa [Function.comp_def] using hh
