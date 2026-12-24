import OMAStatements.S_mo_454573
import Mathlib

open OMA.S_mo_454573

theorem OMA.solution : type_of% @OMA.S_mo_454573.main := by
  intro V hV _
  have h1 : ∀ x : ℝ, gibbs V x * deriv V x + deriv (gibbs V) x = 0 := by
    intro x
    have hd : HasDerivAt (gibbs V) (Real.exp (-V x) * (-deriv V x)) x :=
      ((hV x).hasDerivAt.neg).exp
    rw [hd.deriv]
    unfold gibbs
    ring
  refine ⟨h1, ?_⟩
  intro x
  have hfun : (fun t : ℝ => gibbs V t * deriv V t) = -deriv (gibbs V) := by
    funext t
    simp only [Pi.neg_apply]
    linarith [h1 t]
  rw [hfun, deriv.neg]
  ring
