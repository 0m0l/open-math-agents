import OMAStatements.S_mo_327887
import Mathlib

open OMA.S_mo_327887

theorem OMA.solution : type_of% @OMA.S_mo_327887.main := by
  intro hd
  have hs : DifferentiableAt ℝ (fun y : ℝ => |1+y|) 1 :=
    (differentiableAt_const (c := (1:ℝ)) |>.add differentiableAt_id).abs_of_pos (by norm_num)
  have smooth := ((hs.neg.div_const 4).exp)
  have hf : DifferentiableAt ℝ (fun y : ℝ => Real.exp (-|1-y|/4)) 1 := by
    simpa [displayed, Pi.sub_def] using hd.sub smooth
  have hc : DifferentiableAt ℝ (fun y : ℝ => -|1-y|/4) 1 := by
    simpa using hf.log (Real.exp_ne_zero _)
  have shift : DifferentiableAt ℝ (fun y : ℝ => 1-y) 0 := by fun_prop
  have h0 : DifferentiableAt ℝ (fun y : ℝ => -|y|/4) 0 := by
    have hc' : DifferentiableAt ℝ (fun y : ℝ => -|1-y|/4) (1-0) := by simpa using hc
    simpa [Function.comp_def] using hc'.comp 0 shift
  apply not_differentiableAt_abs_zero
  have recover : (abs : ℝ → ℝ) = fun y : ℝ => -4 * (-|y| / 4) := by
    funext y
    ring
  rw [recover]
  exact h0.const_mul (-4 : ℝ)
