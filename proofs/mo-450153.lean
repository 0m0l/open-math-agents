import OMAStatements.S_mo_450153
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel

/-! Translate each cyclic labeling so that `none` has label zero. -/

open OMA.S_mo_450153

private def anchorCyclicOrder {α : Type} {n : ℕ} (e : Option α ≃ ZMod (n + 1)) :
    { f : Option α ≃ ZMod (n + 1) // f none = 0 } :=
  ⟨e.trans (Equiv.subRight (e none)), sub_self _⟩

private def normalizedOrder (α : Type) (n : ℕ) :
    CyclicOrder α n ≃ { f : Option α ≃ ZMod (n + 1) // f none = 0 } where
  toFun := Quotient.lift anchorCyclicOrder (by
    intro e f h
    obtain ⟨c, hc⟩ := h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change e x - e none = f x - f none
    rw [hc x, hc none]
    abel)
  invFun f := Quotient.mk _ f.val
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro e
    apply Quotient.sound
    exact ⟨e none, fun x => (sub_add_cancel (e x) (e none)).symm⟩
  right_inv := by
    intro f
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change f.val x - f.val none = f.val x
    rw [f.property, sub_zero]

private def linearOrder (α : Type) (n : ℕ) :
    { f : Option α ≃ ZMod (n + 1) // f none = 0 } ≃ (α ≃ Fin n) :=
  (Equiv.optionSubtype (0 : ZMod (n + 1))).trans
    (Equiv.equivCongr (Equiv.refl α) (finSuccAboveEquiv (0 : Fin (n + 1))).symm)

theorem OMA.solution : type_of% @OMA.S_mo_450153.main := by
  intro α n
  refine ⟨(normalizedOrder α n).trans (linearOrder α n), ?_⟩
  intro σ q
  refine Quotient.inductionOn q ?_
  intro e
  apply Equiv.ext
  intro x
  rfl
