import OMAStatements.S_mo_392549
import Mathlib

/-!
The statement is false as formalised: take `V` the empty scheme with its unique map to `Spec ℚ`.
It is an open immersion, hence smooth, separated, locally of finite type and quasi-compact, and
every subset of an empty space is dense. But there is no morphism `Spec ℚ ⟶ ∅`, since the image
of the closed point would be a point of the empty scheme.
-/

open AlgebraicGeometry CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392549.main) := by
  intro h
  obtain ⟨f, -⟩ := h ∅ (Scheme.emptyTo _) inferInstance inferInstance inferInstance inferInstance
    (by intro _ _ _ _ _ _ x; exact isEmptyElim x)
  exact isEmptyElim (f (IsLocalRing.closedPoint ℚ))
