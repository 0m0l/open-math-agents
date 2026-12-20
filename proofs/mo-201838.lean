import OMAStatements.S_mo_201838
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_201838 OMA.S_mo_201838.Vertex

namespace OMA.H_mo_201838

def ca : Quiver.Path C A := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inl rfl⟩⟩

def cb : Quiver.Path C B := Quiver.Hom.toPath ⟨Or.inl ⟨Or.inr rfl, Or.inr rfl⟩⟩

theorem path_to_P : ∀ x : Vertex, Quiver.Path x P → x = P := by
  intro x p
  cases p with
  | nil => rfl
  | cons q e =>
    rcases e with ⟨⟨_, h | h⟩ | ⟨_, h⟩⟩ <;> cases h

end OMA.H_mo_201838

theorem OMA.solution : type_of% @OMA.S_mo_201838.main := by
  intro r ⟨hl⟩
  let f := hl.lift (BinaryFan.mk ((CategoryTheory.Quotient.functor r).map OMA.H_mo_201838.ca)
    ((CategoryTheory.Quotient.functor r).map OMA.H_mo_201838.cb))
  obtain ⟨g, -⟩ := (CategoryTheory.Quotient.functor r).map_surjective f
  have := OMA.H_mo_201838.path_to_P C g
  cases this
