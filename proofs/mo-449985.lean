import OMAStatements.S_mo_449985
import Mathlib

open OMA.S_mo_449985

theorem OMA.solution : type_of% @OMA.S_mo_449985.main := by
  have hp (x : ℝ) : 0 < 1 + Real.exp (-x) := by
    positivity
  have he (x : ℝ) :
      HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    convert (hasDerivAt_id x).neg.exp using 1 <;> simp
  have hd (x : ℝ) :
      HasDerivAt f (Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
    have hg := (hasDerivAt_const x (1 : ℝ)).add (he x)
    change HasDerivAt (fun y : ℝ => 1 / (1 + Real.exp (-y))) _ x
    convert (hasDerivAt_const x (1 : ℝ)).div hg (ne_of_gt (hp x)) using 1 <;>
      first | rfl | simp
  have hs : ContDiff ℝ ⊤ (fun x : ℝ => Real.exp (-x)) := by
    fun_prop
  have ht : ContDiff ℝ ⊤ (fun x : ℝ => 1 + Real.exp (-x)) :=
    contDiff_const.add hs
  refine ⟨?_, ?_, ?_, ?_, hd, ?_⟩
  · intro x
    exact div_pos (Real.exp_pos _) (pow_pos (hp x) _)
  · exact hs.div (ht.pow 4) (fun x => pow_ne_zero 4 (ne_of_gt (hp x)))
  · exact contDiff_const.div ht (fun x => ne_of_gt (hp x))
  · refine ⟨0, 1, ne_of_lt ?_⟩
    unfold f
    apply (div_lt_div_iff₀ (hp 0) (hp 1)).2
    have hlt : Real.exp (-(1 : ℝ)) < Real.exp (-(0 : ℝ)) :=
      Real.exp_lt_exp.mpr (by norm_num)
    linarith
  · intro x
    rw [(hd x).deriv]
    unfold f h
    field_simp [ne_of_gt (hp x), ne_of_gt (Real.exp_pos (-x))] <;> ring
