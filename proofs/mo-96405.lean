import OMAStatements.S_mo_96405
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_96405.main := by
  intro L P Q hL hP hQ h0
  refine ⟨rfl, ?_⟩
  refine (hL.hasDerivAt.add (hQ.hasDerivAt.div hP.hasDerivAt h0)).deriv.trans ?_
  ring
