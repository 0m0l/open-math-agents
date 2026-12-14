import OMAStatements.S_mo_450199
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450199.main) := by
  intro h
  have hv : OMA.S_mo_450199.v 1 0 0 2 = fun s : ℝ => -(1 / 2) * s ^ 2 + s := by
    funext s
    simp only [OMA.S_mo_450199.v]
    ring
  have hd : ∀ x : ℝ, HasDerivAt (fun s : ℝ => -(1 / 2) * s ^ 2 + s) (-x + 1) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).add (hasDerivAt_id' x)
    refine this.congr_deriv ?_
    push_cast
    ring
  have h1 : deriv (fun s : ℝ => -(1 / 2) * s ^ 2 + s) = fun x => -x + 1 := by
    funext x
    exact (hd x).deriv
  have h2 : deriv (fun x : ℝ => -x + 1) 1 = -1 := by
    have := ((hasDerivAt_id (1 : ℝ)).neg).add_const (1 : ℝ)
    exact this.deriv.trans (by norm_num)
  have := h 1 0 0 2 one_pos le_rfl (by norm_num) 1 ⟨by norm_num, by norm_num⟩
  rw [hv, h1, h2] at this
  norm_num at this
