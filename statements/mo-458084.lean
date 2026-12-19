import Mathlib.SetTheory.Ordinal.Family

/-!
# Global choice without extensionality

Source: https://mathoverflow.net/questions/458084

The language has equality, membership, and a unary choice function. The
separation and collection fields quantify over formulas with arbitrarily many
set parameters. The power set field is the coextensional representative
principle in the question. The source comments retain Foundation.

The target is the model-theoretic assertion that every such structure has
a universe well-order definable by a formula with finitely many set parameters.
A countermodel will in fact rule out every definable strict total order.
-/

namespace OMA.S_mo_458084

inductive Term (n : ℕ) : Type
  | var : Fin n → Term n
  | choose : Term n → Term n

inductive Formula : ℕ → Type
  | falsum {n : ℕ} : Formula n
  | eq {n : ℕ} : Term n → Term n → Formula n
  | mem {n : ℕ} : Term n → Term n → Formula n
  | imp {n : ℕ} : Formula n → Formula n → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n

def Term.eval {M : Type 1} {n : ℕ} (C : M → M) (v : Fin n → M) : Term n → M
  | .var i => v i
  | .choose t => C (t.eval C v)

def Formula.eval {M : Type 1} (E : M → M → Prop) (C : M → M) :
    {n : ℕ} → (Fin n → M) → Formula n → Prop
  | _, _, .falsum => False
  | _, v, .eq s t => s.eval C v = t.eval C v
  | _, v, .mem s t => E (s.eval C v) (t.eval C v)
  | _, v, .imp p q => p.eval E C v → q.eval E C v
  | _, v, .all p => ∀ x, p.eval E C (Fin.cons x v)

/-- Satisfaction of the theory, including all instances of both schemas. -/
structure Models {M : Type 1} (E : M → M → Prop) (C : M → M) : Prop where
  empty : ∃ e, ∀ z, ¬ E z e
  pairing : ∀ x y, ∃ a, ∀ z, E z a ↔ z = x ∨ z = y
  union : ∀ a, ∃ b, ∀ z, E z b ↔ ∃ y, E y a ∧ E z y
  infinity : ∃ a, (∃ e, E e a ∧ ∀ z, ¬ E z e) ∧
    ∀ x, E x a → ∃ y, E y a ∧ ∀ z, E z y ↔ E z x ∨ z = x
  foundation : ∀ a, (∃ x, E x a) → ∃ x, E x a ∧ ∀ z, E z x → ¬ E z a
  separation : ∀ (n : ℕ) (p : Formula (n + 1)) (v : Fin n → M) a,
    let P := fun z => p.eval E C (Fin.cons z v)
    ∃ b, ∀ z, E z b ↔ E z a ∧ P z
  collection : ∀ (n : ℕ) (p : Formula (n + 1 + 1)) (v : Fin n → M) a,
    let P := fun x y => p.eval E C (Fin.cons x (Fin.cons y v))
    (∀ x, E x a → ∃ y, P x y) → ∃ b, ∀ x, E x a → ∃ y, E y b ∧ P x y
  weakPower : ∀ a, ∃ b, ∀ s, (∀ z, E z s → E z a) →
    ∃ m, E m b ∧ ∀ z, E z m ↔ E z s
  chooseNonempty : ∀ a, (∃ x, E x a) → E (C a) a
  chooseEmpty : ∀ a, (∀ x, ¬ E x a) → C a = a

/-- Global well-ordering means a strict total ordering with a least element
in every nonempty definable subclass, allowing set parameters. -/
def HasDefinableGlobalWellOrder {M : Type 1} (E : M → M → Prop) (C : M → M) :
    Prop :=
  ∃ (n : ℕ) (p : Formula (n + 1 + 1)) (v : Fin n → M),
    let R := fun x y => p.eval E C (Fin.cons x (Fin.cons y v))
    (∀ x, ¬ R x x) ∧
    (∀ x y z, R x y → R y z → R x z) ∧
    (∀ x y, x ≠ y → R x y ∨ R y x) ∧
    ∀ (m : ℕ) (q : Formula (m + 1)) (w : Fin m → M),
      let P := fun x => q.eval E C (Fin.cons x w)
      (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → x = y ∨ R x y

/-- The proposed implication from the theory to a definable global well-order. -/
theorem main : ∀ (M : Type 1) (E : M → M → Prop) (C : M → M),
    Models E C → HasDefinableGlobalWellOrder E C := by sorry

end OMA.S_mo_458084
