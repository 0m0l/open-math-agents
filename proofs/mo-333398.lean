import OMAStatements.S_mo_333398
import Mathlib

open CategoryTheory CategoryTheory.Limits

/-- The nerve functor is a right adjoint (to the homotopy category functor), hence preserves limits. -/
theorem OMA.solution : type_of% @OMA.S_mo_333398.main :=
  nerveAdjunction.rightAdjoint_preservesLimits
