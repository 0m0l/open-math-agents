import Mathlib.ModelTheory.Definability

/-!
# Bounded replacement and infinity interpret ZF

Source: https://mathoverflow.net/questions/291007

The source replacement schema quantifies over first-order formulas with
parameters. Its hypothesis bounds each fiber over the input object by subsets
of a single object. Together with the usual infinity axiom it admits a fixed
first-order interpretation of all ZF axioms, with an explicit domain formula,
interpreted equality and a truth-preserving translation. The source structure
need not satisfy extensionality, foundation, pairing, union or powerset.
-/

open FirstOrder

namespace OMA.S_mo_291007

universe u v w

variable {M : Type u} {α : Type v}

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def MemLanguage : FirstOrder.Language := ⟨fun _ ↦ Empty, MembershipSymbol⟩

def memSymbol : MemLanguage.Relations 2 := .mem

abbrev memStructure {M : Type u} (r : M → M → Prop) : MemLanguage.Structure M where
  funMap := fun f => Empty.elim (show Empty from f)
  RelMap | .mem => fun x => r (x 0) (x 1)

/-- Left indices are parameters and right indices are free variables. A Mathlib
formula contains only finitely many appearances, even when the context is large. -/
def value (v : α → M) : M ⊕ α → M :=
  Sum.elim id v

/-- First-order definability with parameters in the sole membership relation.
Internally the parameters use a separate set of free variable names assigned
their given values. -/
def FO (r : M → M → Prop) (p : (α → M) → Prop) : Prop :=
  letI : MemLanguage.Structure M := memStructure r
  ∃ φ : MemLanguage.Formula (M ⊕ α), ∀ v : α → M, φ.Realize (value v) ↔ p v

def Subset (r : M → M → Prop) (a b : M) : Prop :=
  ∀ z, r z a → r z b

def Coext (r : M → M → Prop) (a b : M) : Prop :=
  ∀ z, r z a ↔ r z b

def Definable₁ (r : M → M → Prop) (p : M → Prop) : Prop :=
  FO r (fun v : Unit → M => p (v ()))

def Definable₂ (r : M → M → Prop) (p : M → M → Prop) : Prop :=
  FO r (fun v : Fin 2 → M => p (v 0) (v 1))

/-- Every fiber is bounded by a set of which its outputs are subsets. The
bound is allowed to depend on the input and is only required on the given
index set, as in the MathOverflow question. -/
def BoundedReplacement (r : M → M → Prop) : Prop :=
  ∀ p : M → M → Prop, Definable₂ r p → ∀ A,
    (∀ x, r x A → ∃ z, ∀ y, p x y → Subset r y z) →
    ∃ B, ∀ y, r y B ↔ ∃ x, r x A ∧ p x y

def EmptyObject (r : M → M → Prop) (a : M) : Prop :=
  ∀ y, ¬r y a

def IsSuccessor (r : M → M → Prop) (a b : M) : Prop :=
  ∀ y, r y b ↔ r y a ∨ y = a

def Infinity (r : M → M → Prop) : Prop :=
  ∃ I e, EmptyObject r e ∧ r e I ∧ ∀ x, r x I → ∃ y, r y I ∧ IsSuccessor r x y

/-- The ZF axioms in a membership structure. Definability with parameters is
expressed by actual first-order membership formulas, so separation and
replacement are ordinary first-order schemas. -/
structure IsZFModel {M : Type*} (r : M → M → Prop) : Prop where
  extensionality : ∀ a b, Coext r a b → a = b
  empty : ∃ e, EmptyObject r e
  pairing : ∀ a b, ∃ p, ∀ x, r x p ↔ x = a ∨ x = b
  union : ∀ a, ∃ b, ∀ x, r x b ↔ ∃ y, r y a ∧ r x y
  power : ∀ a, ∃ b, ∀ x, r x b ↔ Subset r x a
  infinity : Infinity r
  separation : ∀ (p : M → Prop), Definable₁ r p → ∀ a, ∃ b, ∀ x, r x b ↔ r x a ∧ p x
  replacement : ∀ (p : M → M → Prop), Definable₂ r p → ∀ a,
    (∀ x, r x a → ∃! y, p x y) → ∃ b, ∀ y, r y b ↔ ∃ x, r x a ∧ p x y
  foundation : ∀ a, (∃ x, r x a) → ∃ x, r x a ∧ ∀ y, r y a → ¬r y x

/-- Truth of a membership formula in the structure with relation `r`. -/
def Holds (r : M → M → Prop) (φ : MemLanguage.Formula α) (v : α → M) : Prop :=
  letI := memStructure r
  φ.Realize v

/-- A single syntactic interpretation is required for every source model.
The quotient map identifies exactly the interpreted equals and preserves
membership and the truth of all interpreted formulas. -/
def UniformInterpretation (domain : MemLanguage.Formula Unit)
    (equality : MemLanguage.Formula (Fin 2))
    (translate : (k n : ℕ) → MemLanguage.BoundedFormula (Fin k) n →
      MemLanguage.BoundedFormula (Fin k) n) : Prop :=
  ∀ (M : Type u) (r : M → M → Prop), BoundedReplacement r → Infinity r →
    let D : M → Prop := fun a ↦ Holds r domain (fun _ ↦ a)
    ∃ (N : Type u) (s : N → N → Prop), IsZFModel s ∧
      ∃ q : Subtype D → N, Function.Surjective q ∧
        (∀ a b, q a = q b ↔ Holds r equality ![a.val, b.val]) ∧
        (∀ a b, s (q a) (q b) ↔ r a.val b.val) ∧
        ∀ (k n : ℕ) (φ : MemLanguage.BoundedFormula (Fin k) n)
          (v : Fin k → Subtype D) (w : Fin n → Subtype D),
          (letI := memStructure s; φ.Realize (q ∘ v) (q ∘ w)) ↔
          (letI := memStructure r; (translate k n φ).Realize
            (Subtype.val ∘ v) (Subtype.val ∘ w))

/-- The precise subset-bounded scheme from the question, together with the
usual infinity axiom, interprets the complete first-order theory ZF. -/
theorem main :
    ∃ (domain : MemLanguage.Formula Unit) (equality : MemLanguage.Formula (Fin 2))
      (translate : (k n : ℕ) → MemLanguage.BoundedFormula (Fin k) n →
        MemLanguage.BoundedFormula (Fin k) n),
      UniformInterpretation.{u} domain equality translate := by
  sorry

end OMA.S_mo_291007
