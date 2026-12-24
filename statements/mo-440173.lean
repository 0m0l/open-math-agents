import Mathlib

namespace OMA.S_mo_440173

namespace NF
abbrev Rel (M : Type) := M → M → Prop
abbrev Ctx (M I : Type) := ℤ → (I → M) → Prop

-- Variables are projections from a context of assignments. Each has an integer
-- level. Parameters may occur at any level (use separate free variables).
inductive Lift {M I : Type} (D : Ctx M I) (l : ℤ) : Ctx M (I × M) where
  | here : Lift D l l Prod.snd
  | old {n x} : D n x → Lift D l n (fun i => x i.1)

def EmptyCtx (M : Type) : Ctx M Unit := fun _ _ => False
abbrev One (M : Type) := Lift (EmptyCtx M) 0

inductive Var {M I : Type} (D : Ctx M I) (n : ℤ) : (I → M) → Prop where
  | var {x} : D n x → Var D n x
  | const (a : M) : Var D n (fun _ => a)

-- Inductive presentation of the semantics of finite stratified formulas.
inductive Form {M : Type} (r : Rel M) : {I : Type} → Ctx M I → (I → Prop) → Prop where
  | eq {I D n} {x y : I → M} : Var D n x → Var D n y → Form r D (fun i => x i = y i)
  | mem {I D n} {x y : I → M} : Var D n x → Var D (n+1) y → Form r D (fun i => r (x i) (y i))
  | neg {I} {D : Ctx M I} {p} : Form r D p → Form r D (fun i => ¬ p i)
  | and {I} {D : Ctx M I} {p q} : Form r D p → Form r D q → Form r D (fun i => p i ∧ q i)
  | or {I} {D : Ctx M I} {p q} : Form r D p → Form r D q → Form r D (fun i => p i ∨ q i)
  | imp {I} {D : Ctx M I} {p q} : Form r D p → Form r D q → Form r D (fun i => p i → q i)
  | iff {I} {D : Ctx M I} {p q} : Form r D p → Form r D q → Form r D (fun i => p i ↔ q i)
  | ex {I} {D : Ctx M I} {q : I → M → Prop} (n : ℤ) :
      Form r (Lift D n) (fun i => q i.1 i.2) → Form r D (fun i => ∃ x, q i x)
  | all {I} {D : Ctx M I} {q : I → M → Prop} (n : ℤ) :
      Form r (Lift D n) (fun i => q i.1 i.2) → Form r D (fun i => ∀ x, q i x)

variable {M : Type}
def Rep (r : Rel M) (p : M → Prop) := ∃ a, ∀ x, r x a ↔ p x

def Duo (r : Rel M) (x y a : M) := ∀ z, r z a ↔ z = x ∨ z = y
def Pair (r : Rel M) (x y p : M) :=
  ∃ a b, Duo r x x a ∧ Duo r x y b ∧ Duo r a b p
def Edge (r : Rel M) (g x y : M) := ∃ p, Pair r x y p ∧ r p g

-- A Kuratowski graph representing an injection of V into a proper part of V.
-- Equivalently extend an injection on a set by the identity outside it.
def Shift (r : Rel M) (g : M) :=
  ∃ f : M → M, Function.Injective f ∧ (∃ b, ∀ x, f x ≠ b) ∧
    ∀ x y, Edge r g x y ↔ f x = y

def Same (r : Rel M) (a b : M) := ∀ x, r x a ↔ r x b
structure Minus (r : Rel M) (u : Bool) : Prop where
  two : ∃ x y : M, x ≠ y
  inhabited : ∀ a, ∃ x, r x a
  comp : ∀ p : M → Prop, Form r (One M) (fun i => p i.2) → (∃ x, p x) → Rep r p
  ext : ∃ v, ∀ a b, Same r a b → a = b ∨ (u = true ∧ Same r a v)
  inf : u = true → ∃ g, Shift r g

-- Pure membership presentation of NFU, with weak extensionality.
structure Full (r : Rel M) (u : Bool) : Prop where
  comp : ∀ p : M → Prop, Form r (One M) (fun i => p i.2) → Rep r p
  ext : ∀ a b, Same r a b → a = b ∨ (u = true ∧ ¬ ∃ x, r x a)
  inf : u = true → ∃ g, Shift r g

-- Uniform, full-domain, first-order interpretation with parameters.
-- A fixed defining formula for the admissible parameters and a fixed
-- membership formula work in every source model.
inductive Formula where
  | eq (x y : ℕ)
  | mem (x y : ℕ)
  | neg (p : Formula)
  | and (p q : Formula)
  | ex (x : ℕ) (p : Formula)

def Formula.eval (r : Rel M) (s : ℕ → M) : Formula → Prop
  | .eq x y => s x = s y
  | .mem x y => r (s x) (s y)
  | .neg p => ¬ p.eval r s
  | .and p q => p.eval r s ∧ q.eval r s
  | .ex x p => ∃ a, p.eval r (Function.update s x a)

def Interprets (u : Bool) :=
  ∃ guard body : Formula, ∀ (A : Type) (r : Rel A), Minus r u →
    (∃ s, guard.eval r s) ∧ ∀ s, guard.eval r s →
      Full (fun x y => body.eval r (Function.update (Function.update s 0 x) 1 y)) u
end NF

theorem main : NF.Interprets false ∧ NF.Interprets true := by sorry

end OMA.S_mo_440173
