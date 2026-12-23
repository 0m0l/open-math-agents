import Mathlib

namespace OMA.S_mo_172331

inductive RelSym where
  | mk (arity : Nat)

def RelSym.arity : RelSym → Nat
  | .mk n => n

abbrev Var := Nat

inductive Formula where
  | atom (R : RelSym) (xs : Fin (RelSym.arity R) → Var)
  | neg (φ : Formula)
  | imp (φ ψ : Formula)
  | box (φ : Formula)

structure LModel (D : Type) where
  rel : (R : RelSym) → (Fin (RelSym.arity R) → D) → Prop

def Sat {D : Type} (M : LModel D) (A : Var → D) : Formula → Prop
  | Formula.atom R xs => M.rel R (fun i => A (xs i))
  | Formula.neg φ => ¬ Sat M A φ
  | Formula.imp φ ψ => Sat M A φ → Sat M A ψ
  | Formula.box φ => ∀ M' : LModel D, Sat M' A φ

def diamond (φ : Formula) : Formula :=
  Formula.neg (Formula.box (Formula.neg φ))

theorem main :
    ∀ {D : Type} (M : LModel D) (A : Var → D)
      (R : RelSym) (xs : Fin (RelSym.arity R) → Var),
      Sat M A (diamond (Formula.atom R xs)) := by
  sorry

end OMA.S_mo_172331
