import OMAStatements.S_mo_476639
import Mathlib

private lemma dx (y : ℝ) : deriv (fun x : ℝ => 1 - x^2 - y^2) = fun x => -(2*x) := by
  funext x
  exact (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).sub (hasDerivAt_const x (y^2))).deriv.trans (by simp only [id_eq]; ring)

private lemma dy (x : ℝ) : deriv (fun y : ℝ => 1 - x^2 - y^2) = fun y => -(2*y) := by
  funext y
  exact ((hasDerivAt_const y (1-x^2)).sub ((hasDerivAt_id y).pow 2)).deriv.trans (by simp only [id_eq]; ring)

private lemma dd : deriv (fun x : ℝ => -(2*x)) = fun _ => -2 := by
  funext x
  exact (((hasDerivAt_id x).const_mul 2).neg).deriv.trans (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_476639.main := by
  refine ⟨?_, ?_, fun x y => 0, fun x y => 1 - x^2 - y^2, ?_, ?_, ?_, ?_, ?_, fun x y h => ⟨rfl, by linarith⟩⟩
  · intro ξ h
    show 0 < ξ.1^2 + ξ.2^2
    have hn : ξ.1 ≠ 0 ∨ ξ.2 ≠ 0 := not_and_or.mp fun hh => h (Prod.ext_iff.mpr hh)
    rcases hn with hn | hn <;> nlinarith [sq_pos_of_ne_zero hn, sq_nonneg ξ.1, sq_nonneg ξ.2]
  · exact ⟨1, one_pos, by simp [OMA.S_mo_476639.principalSymbol]⟩
  · fun_prop
  · fun_prop
  · norm_num
  · intro x y h
    simp [OMA.S_mo_476639.L]
  · intro x y h
    simp only [OMA.S_mo_476639.L, dx, dy, dd]
    ring
