import Mathlib.Data.Fin.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Homoiconicity via free algebras and substitution

Source: infogulch, MathOverflow 390407, "What is the category of homoiconicity?"
https://mathoverflow.net/questions/390407/what-is-the-category-of-homoiconicity

The question asks for a categorical description of the relationship between
programs and a language's primitive data. Here is an intensional model,
using the free term monad of an arbitrary finitary signature and the
primitive S-expressions of a Lisp-like language. Programs retain their tree
structure, even when they have identical denotations. An operation is
represented by a proper list headed by its symbol. Raw pairs can also form
malformed programs. Well-formedness is specified by an independent grammar.

In Set, take variable sets as objects and simultaneous substitutions
X → Term ar Y as arrows X → Y. We give the substitution laws, and an
identity-on-objects isomorphism onto the subcategory of substitutions by
well-formed data. The hom-set bijection is written as unique lifting.
Preserving substitution includes naturality under variable renaming.
The final universal property shows that well-formed primitive data are
the free algebra on X. It permits both ordinary semantics and transformations
whose values are again code. No identification by program behaviour is used.
-/

-- Credit: @fallen-blossom

namespace OMA.S_mo_390407

inductive Term {Op : Type} (ar : Op → ℕ) (X : Type) where
  | var (x : X)
  | app (o : Op) (args : Fin (ar o) → Term ar X)

inductive Datum (Op X : Type) where
  | atom (x : X)
  | symbol (o : Op)
  | nil
  | pair (head tail : Datum Op X)

variable {Op X Y : Type} {ar : Op → ℕ}

def pack : {n : ℕ} → (Fin n → Datum Op X) → Datum Op X
  | 0, _ => .nil
  | n + 1, f => .pair (f 0) (pack (n := n) fun i => f i.succ)

def encode : Term ar X → Datum Op X
  | .var x => .atom x
  | .app o f => .pair (.symbol o) (pack fun i => encode (f i))

inductive Well (ar : Op → ℕ) : Datum Op X → Prop where
  | atom (x : X) : Well ar (.atom x)
  | app (o : Op) (f : Fin (ar o) → Datum Op X) (h : ∀ i, Well ar (f i)) :
      Well ar (.pair (.symbol o) (pack f))

def substTerm (σ : X → Term ar Y) : Term ar X → Term ar Y
  | .var x => σ x
  | .app o f => .app o fun i => substTerm σ (f i)

def substData (σ : X → Datum Op Y) : Datum Op X → Datum Op Y
  | .atom x => σ x
  | .symbol o => .symbol o
  | .nil => .nil
  | .pair h t => .pair (substData σ h) (substData σ t)

def IsEvaluation {A : Type} (η : X → A) (op : (o : Op) → (Fin (ar o) → A) → A)
    (e : {d : Datum Op X // Well ar d} → A) : Prop :=
  (∀ x, e ⟨.atom x, .atom x⟩ = η x) ∧
  (∀ (o : Op) (f : Fin (ar o) → Datum Op X) (h : ∀ i, Well ar (f i)),
    e ⟨.pair (.symbol o) (pack f), .app o f h⟩ = op o (fun i => e ⟨f i, h i⟩))

theorem main :
    ∀ {Op : Type} (ar : Op → ℕ),
    (∀ {X : Type} (t : Term ar X), substTerm Term.var t = t) ∧
    (∀ {X Y Z : Type} (σ : X → Term ar Y) (τ : Y → Term ar Z) (t : Term ar X),
      substTerm τ (substTerm σ t) = substTerm (fun x => substTerm τ (σ x)) t) ∧
    (∀ {X : Type} (x : X), encode (Term.var (ar := ar) x) = Datum.atom x) ∧
    (∀ {X : Type} (t : Term ar X), Well ar (encode t)) ∧
    (∀ {X Y : Type} (d : X → Datum Op Y), (∀ x, Well ar (d x)) →
      ∃! σ : X → Term ar Y, ∀ x, encode (σ x) = d x) ∧
    (∀ {X Y : Type} (σ : X → Term ar Y) (t : Term ar X),
      encode (substTerm σ t) = substData (fun x => encode (σ x)) (encode t)) ∧
    (∀ {X Y : Type} (σ : X → Datum Op Y) (d : Datum Op X),
      (∀ x, Well ar (σ x)) → Well ar d → Well ar (substData σ d)) ∧
    (∀ {X A : Type} (η : X → A) (op : (o : Op) → (Fin (ar o) → A) → A),
      ∃! e : {d : Datum Op X // Well ar d} → A, IsEvaluation η op e) := by
  sorry

end OMA.S_mo_390407
