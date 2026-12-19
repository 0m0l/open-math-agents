import Mathlib

/-!
Source: https://mathoverflow.net/questions/188717
Credit: @kent234535
-/

namespace OMA.S_mo_188717

def WolframAxiom {α : Type*} (op : α → α → α) : Prop :=
  ∀ a b c : α, op (op (op a b) c) (op a (op (op a c) a)) = c

def strokeCompl {α : Type*} (op : α → α → α) (a : α) : α :=
  op a a

def strokeSup {α : Type*} (op : α → α → α) (a b : α) : α :=
  op (op a a) (op b b)

def strokeInf {α : Type*} (op : α → α → α) (a b : α) : α :=
  op (op a b) (op a b)

theorem main :
    ∀ {α : Type*} [Nonempty α] (op : α → α → α), WolframAxiom op →
      ∃ (bot top : α),
        (∀ a b : α, strokeSup op a b = strokeSup op b a) ∧
        (∀ a b c : α, strokeSup op a (strokeSup op b c) = strokeSup op (strokeSup op a b) c) ∧
        (∀ a b : α, strokeInf op a b = strokeInf op b a) ∧
        (∀ a b c : α, strokeInf op a (strokeInf op b c) = strokeInf op (strokeInf op a b) c) ∧
        (∀ a b c : α, strokeInf op a (strokeSup op b c) =
          strokeSup op (strokeInf op a b) (strokeInf op a c)) ∧
        (∀ a b c : α, strokeSup op a (strokeInf op b c) =
          strokeInf op (strokeSup op a b) (strokeSup op a c)) ∧
        (∀ a b : α, strokeSup op a (strokeInf op a b) = a) ∧
        (∀ a b : α, strokeInf op a (strokeSup op a b) = a) ∧
        (∀ a : α, strokeSup op a (strokeCompl op a) = top) ∧
        (∀ a : α, strokeInf op a (strokeCompl op a) = bot) ∧
        (∀ a : α, strokeCompl op (strokeCompl op a) = a) ∧
        (∀ a b : α, strokeCompl op (strokeInf op a b) = op a b) := by
  sorry

end OMA.S_mo_188717
