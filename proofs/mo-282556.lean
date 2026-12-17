import OMAStatements.S_mo_282556
import Mathlib
open OMA.S_mo_282556
abbrev H := Multiplicative (ZMod 2 × ZMod 2)
def i : H →* Equiv.Perm (ZMod 2 × ZMod 2) where
  toFun h := Equiv.addLeft h.toAdd
  map_one' := by decide
  map_mul' := by decide
def j : Multiplicative (ZMod 2) →* Equiv.Perm (ZMod 2 × ZMod 2) where
  toFun k := Equiv.addLeft (0,k.toAdd)
  map_one' := by decide
  map_mul' := by decide
def a : Char H where
  toFun h := .ofAdd h.toAdd.1
  map_one' := by decide
  map_mul' := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282556.main) := by
  intro t
  have e := (t _ H _ i j (by decide) (by decide) a 1 (by decide))
  suffices h : ∀ u v, Relation.EqvGen (Edge i j) u v → (u = .inl a ↔ v = .inl a) from nomatch (h _ _ e).mp rfl
  intro u v d
  induction d with
  | rel u v h =>
    obtain ⟨c,rfl,rfl⟩ := h
    simp
    intro e
    have f := congrArg c (show Equiv.prodComm _ _ * i (.ofAdd (1,0)) = i (.ofAdd (0,1)) * Equiv.prodComm _ _ by decide)
    rw [map_mul, map_mul, mul_comm (c _)] at f
    have g := mul_right_cancel f
    change (c.comp i) _ = (c.comp i) _ at g
    rw [e] at g
    exact absurd g (by decide)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
