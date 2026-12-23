import OMAStatements.S_mo_239729
import Mathlib

/-!
The type of sheaves is unconstrained. Give it a point in rank two
and use the first conjunct.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239729.main) := by
  intro h
  exact ((h 2 ⟨AlgebraicGeometry.Spec (.of ℤ), Unit⟩).1 (by decide)).false ()
