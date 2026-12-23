import OMAStatements.S_mo_344796
import Mathlib
open CategoryTheory Bicategory OMA.S_mo_344796

theorem OMA.solution : type_of% @OMA.S_mo_344796.main := by
  intro B _ h
  let op {a b c : B} : H a b → H b c → H a c := Quotient.map₂ (fun f g => f ≫ g) (by
    intro f f' ⟨i⟩ g g' ⟨j⟩
    exact ⟨(whiskerRightIso i g).trans (whiskerLeftIso f' j)⟩)
  refine ⟨@op, fun f g => rfl, ?_, ?_, ?_⟩
  · intro a b x
    induction x using Quotient.inductionOn with
    | _ f => exact ⟨Quotient.sound ⟨leftUnitor f⟩, Quotient.sound ⟨rightUnitor f⟩⟩
  · intro a b c d x y z
    induction x, y, z using Quotient.inductionOn₃ with
    | _ f g k => exact Quotient.sound ⟨associator f g k⟩
  · intro a b x
    induction x using Quotient.inductionOn with
    | _ f =>
      obtain ⟨g, h₁, h₂⟩ := h f
      exact ⟨cls g, Quotient.sound h₁, Quotient.sound h₂⟩
