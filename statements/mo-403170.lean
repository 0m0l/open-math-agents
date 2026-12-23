import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_403170

/-- Simple types with base atoms, unit type, binary products, and non-dependent functions. -/
inductive Ty : Type where
  | atom : Nat → Ty
  | unit : Ty
  | prod : Ty → Ty → Ty
  | arr  : Ty → Ty → Ty

/-- De Bruijn index witnessing that type `A` occurs in context `Γ`. -/
inductive Member : Ty → List Ty → Type where
  | here  : ∀ {A Γ}, Member A (A :: Γ)
  | there : ∀ {A B Γ}, Member A Γ → Member A (B :: Γ)

/-- Depth of a De Bruijn variable index (0 for the innermost binder). -/
def Member.depth : ∀ {A Γ}, Member A Γ → Nat
  | _, _, .here => 0
  | _, _, .there m => 1 + m.depth

/-- Intrinsically typed terms of the simply typed lambda calculus with unit and products. -/
inductive Term : List Ty → Ty → Type where
  | var  : ∀ {Γ A}, Member A Γ → Term Γ A
  | tt   : ∀ {Γ}, Term Γ .unit
  | lam  : ∀ {Γ A B}, Term (A :: Γ) B → Term Γ (.arr A B)
  | app  : ∀ {Γ A B}, Term Γ (.arr A B) → Term Γ A → Term Γ B
  | pair : ∀ {Γ A B}, Term Γ A → Term Γ B → Term Γ (.prod A B)
  | fst  : ∀ {Γ A B}, Term Γ (.prod A B) → Term Γ A
  | snd  : ∀ {Γ A B}, Term Γ (.prod A B) → Term Γ B

/--
Syntactic length of a term without counting lambda type annotations;
variable occurrences count `1 + depth` so deeper De Bruijn indices cost more.
-/
def Term.size : ∀ {Γ A}, Term Γ A → Nat
  | _, _, .var m => 1 + m.depth
  | _, _, .tt => 1
  | _, _, .lam t => 1 + t.size
  | _, _, .app f a => 1 + f.size + a.size
  | _, _, .pair a b => 1 + a.size + b.size
  | _, _, .fst p => 1 + p.size
  | _, _, .snd p => 1 + p.size

/-- One small step of length at most `k` from type `A` to type `B`. -/
def SmallStep (k : Nat) (A B : Ty) : Prop :=
  ∃ f : Term [] (.arr A B), f.size ≤ k

/-- Finite reachability from type `A` to type `B` using steps of length at most `k`. -/
inductive Reachable (k : Nat) : Ty → Ty → Prop where
  | refl : ∀ {A}, Reachable k A A
  | step : ∀ {A B C}, SmallStep k A B → Reachable k B C → Reachable k A C

/-- The S-combinator type `(α → β → γ) → (α → β) → α → γ` as a non-trivial inhabited witness. -/
def SCombTy : Ty :=
  .arr (.arr (.atom 0) (.arr (.atom 1) (.atom 2)))
    (.arr (.arr (.atom 0) (.atom 1)) (.arr (.atom 0) (.atom 2)))

/--
MO 403170: Every true (inhabited) type can be reached from the unit type in finitely many
non-dependent function steps of uniform bounded length `18` (and hence `≤ 1000`), whereas
step length `2` is insufficient even for the identity type `α → α`. Moreover, the calculus
is non-degenerate: `SCombTy` is inhabited while the base atom `atom 0` is uninhabited.
-/
theorem main :
    (∀ A : Ty, Nonempty (Term [] A) → Reachable 18 .unit A) ∧
    (∀ A : Ty, Nonempty (Term [] A) → Reachable 1000 .unit A) ∧
    (¬ Reachable 2 .unit (.arr (.atom 0) (.atom 0))) ∧
    Nonempty (Term [] SCombTy) ∧
    (¬ Nonempty (Term [] (.atom 0))) := by
  sorry

end OMA.S_mo_403170
