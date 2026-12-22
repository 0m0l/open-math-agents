import OMAStatements.S_mo_201838
import Mathlib
open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_201838 OMA.S_mo_201838.Vertex
namespace Solution
lemma noPath (p : Quiver.Path C P) : False := by
  cases p with
  | cons p e =>
    have h := e.down
    simp at h

def ca : Quiver.Path C A := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩
def cb : Quiver.Path C B := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩
end Solution
theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by
  intro r ⟨h⟩
  let f := h.lift (BinaryFan.mk ((CategoryTheory.Quotient.functor r).map Solution.ca)
    ((CategoryTheory.Quotient.functor r).map Solution.cb))
  change Quot _ at f
  induction f using Quot.inductionOn with
  | h p => exact Solution.noPath p
