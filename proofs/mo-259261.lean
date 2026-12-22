import OMAStatements.S_mo_259261
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_259261.main := by
  intro C _ T
  constructor
  · intro h
    have : (T.free ⋙ T.forget).IsRightAdjoint := inferInstance
    exact this
  · intro _ h
    have : (T.free ⋙ T.forget).IsRightAdjoint := h
    have hr : ∀ X : T.Algebra, RegularEpi (T.adj.counit.app X) := by
      intro X
      simp only [Monad.adj_counit]
      exact ⟨_, _, _, _, Monad.beckAlgebraCoequalizer X⟩
    exact isRightAdjoint_triangle_lift T.free T.adj hr
