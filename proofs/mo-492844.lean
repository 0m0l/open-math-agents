import OMAStatements.S_mo_492844
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.WellFounded

open OMA.S_mo_492844

theorem OMA.solution : type_of% @OMA.S_mo_492844.main := by
  constructor
  · intro M r hw he f hf x
    refine hw.induction (C := fun y => f y = y) x ?_
    intro y ih
    apply he
    intro z
    constructor
    · intro hz
      obtain ⟨w, rfl⟩ := f.surjective z
      have hw' := (hf w y).mp hz
      simpa only [ih w hw'] using hw'
    · intro hz
      simpa only [ih z hz] using (hf z y).mpr hz
  · refine ⟨Bool, Eq, ?_, ?_, Equiv.swap false true, ?_, false, ?_⟩
    · intro x y h
      exact (h x).mp rfl
    · intro h
      exact h.irrefl.irrefl false rfl
    · intro x y
      exact ⟨fun h => (Equiv.swap false true).injective h, fun h => congrArg (Equiv.swap false true) h⟩
    · rw [Equiv.swap_apply_left]
      decide
