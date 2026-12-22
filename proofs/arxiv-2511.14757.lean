import OMAStatements.S_arxiv_2511_14757
import Mathlib

open InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14757.main := by
  intro d η s hη hs x y
  dsimp only
  let c := (2 * Real.pi * η * (1 - s)) ^ (-(d : ℝ) / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  let w := (-1 : ℝ) / (2 * η * (1-s))
  have heq : (fun z : EuclideanSpace ℝ (Fin d) =>
      Real.log (c * Real.exp (-‖z-y‖^2 / (2*η*(1-s))))) =
      fun z => Real.log c + w * ‖z-y‖^2 := by
    funext z
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [w]
    ring
  change η • gradient _ x = _
  rw [heq]
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).norm_sq
  have hf := (hd.const_mul w).const_add (Real.log c)
  have hg : HasGradientAt (fun z => Real.log c + w * ‖z-y‖^2)
      ((2*w) • (x-y)) x := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    convert hf using 1
    all_goals first
      | rfl
      | ext v; simp [toDual_apply_apply, real_inner_smul_left, innerSL_apply_apply] <;> ring
  rw [hg.gradient, smul_smul, ← neg_sub x y, smul_neg, ← neg_smul]
  congr 1
  dsimp [w]
  field_simp
