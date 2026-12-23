import OMAStatements.S_mo_268533
import Mathlib

namespace OMA.MO268533

open OMA.S_mo_268533

open OMA.S_mo_268533

open OMA.S_mo_268533.Sheet
theorem main' : 
    (∀ i, p (p i) = i ∧ q (q i) = i) ∧
    (braid a = c ∧ braid c = b ∧ braid b = a) ∧
    right (right (right (left (left (left colors))))) = colors ∧
    ¬ ∃ f : Sheet → Sheet, (∀ i j, f i = f j → i = j) ∧ intertwines f (left colors)
    := by
  refine ⟨fun i => by cases i <;> exact ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> cases i <;> rfl
  · rintro ⟨f, -, h1, -, h3⟩
    have e : (OMA.S_mo_268533.left OMA.S_mo_268533.colors).1 (f OMA.S_mo_268533.Sheet.a) = (OMA.S_mo_268533.left OMA.S_mo_268533.colors).2.2 (f OMA.S_mo_268533.Sheet.a) := (h1 OMA.S_mo_268533.Sheet.a).symm.trans (h3 OMA.S_mo_268533.Sheet.a)
    revert e
    cases f OMA.S_mo_268533.Sheet.a <;> intro e <;> cases e

end OMA.MO268533

theorem OMA.solution : type_of% @OMA.S_mo_268533.main := by
  exact OMA.MO268533.main'
