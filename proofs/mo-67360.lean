import OMAStatements.S_mo_67360
import Mathlib
open OMA.S_mo_67360
private def aut : L.Equiv (Bool × Role) (Bool × Role) where
  toFun x := (!x.1, x.2)
  invFun x := (!x.1, x.2)
  left_inv _ := by simp
  right_inv _ := by simp
  map_fun' f := nomatch f
  map_rel' r x := by cases r; show Adj _ _ ↔ Adj _ _; simp [Adj]
theorem OMA.solution : type_of% @OMA.S_mo_67360.main := by
  intro i ⟨φ, h⟩
  have := (h !i).1 ((FirstOrder.Language.StrongHomClass.realize_formula aut φ (v := fun _ => (i, Role.symbol))).2 ((h i).2 rfl))
  cases i <;> contradiction
