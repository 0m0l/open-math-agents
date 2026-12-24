import OMAStatements.S_mo_489966
import Mathlib
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)
open CategoryTheory OMA.S_mo_489966

theorem OMA.solution : type_of% @OMA.S_mo_489966.main := by
  intro G _ F
  have s : (compare G F).Surjective := by
    intro c
    choose x h using fun n => (c.1 n).exists_rep
    have t n : Nonempty ((F n).obj (x (n + 1)) ≅ x n) := by
      have := c.2 n
      rw [← h, ← h] at this
      exact Quotient.exact this
    exact ⟨⟦⟨x, fun n => (t n).some⟩⟧, Subtype.ext (funext h)⟩
  refine ⟨s, fun _ => ⟨?_, s⟩⟩
  rintro ⟨x⟩ ⟨y⟩ h
  have ⟨e⟩ : Nonempty (x.obj 0 ≅ y.obj 0) := Quotient.exact (congrArg (·.1 0) h)
  let f n : x.obj n ⟶ y.obj n := n.rec e.hom fun n g => (F n).preimage ((x.trans n).hom ≫ g ≫ (y.trans n).inv)
  exact Quotient.sound ⟨fun n => (Groupoid.isoEquivHom ..).symm (f n), fun n => by simp [f]⟩
