import Mathlib

/-!
# Characterization of externally definable sets

Source: https://mathoverflow.net/questions/179918
Credit: @bufoproover

Let U be a saturated first-order L-structure of strongly inaccessible
cardinality κ. Saturation means that every complete one-variable type over
a subset A of U of cardinality less than κ is realized in U. We express this
by requiring that the type over A of any element of an elementary extension
be realized in U. The extension ranges over the maximum of the universes of
the domain, function symbols, and relation symbols, which suffices by compactness.

For D ⊆ U, expand U by a fresh unary predicate interpreted as D. For A ⊆ U,
let e(D/A) consist of all C ⊆ U whose expansions agree with the expansion
by D on every first-order formula with parameters from A. Write e(D) for
e(D/∅).

Is there an easy condition on e(D) that characterizes external definability?
A set D is externally definable if D = {a ∈ U : φ(x; a) ∈ p} for some
L-formula φ(x; z) and some complete type p over U in the variables x.
Equivalently, D is the trace on U of φ(b; z) for a tuple b in an elementary
extension. The block x has any finite length n, including zero, and is
indexed by Fin n; z is a single variable indexed by Unit.

The affirmative characterization is that there are a member C of e(D) and
one L-formula φ(x; z) such that for every finite subset F of U there is a
tuple b from U with a ∈ C if and only if φ(b; a) holds in U for every a ∈ F.
The formula and C are fixed across all F, and b may depend on F.

As motivation, the source notes that ordinary definability is characterized
by e(D/A) being finite, a singleton, or of cardinality less than κ for some
small parameter set A. Finite VC-dimension of e(D/A) for some such A
suffices for external definability, but the converse can fail without NIP.
The question imposes no NIP assumption.
-/

namespace OMA.S_mo_179918

abbrev unaryLanguage : FirstOrder.Language.{0, 0} :=
  ⟨fun _ => Empty, fun n => PLift (n = 1)⟩

abbrev predicateExpansion (L : FirstOrder.Language) {U : Type*} [L.Structure U]
    (D : Set U) : (L.sum unaryLanguage).Structure U where
  funMap := fun {_} f xs =>
    match f with
    | Sum.inl g => FirstOrder.Language.Structure.funMap (L := L) g xs
    | Sum.inr h => Empty.elim h
  RelMap := fun {_} r xs =>
    match r with
    | Sum.inl q => FirstOrder.Language.Structure.RelMap (L := L) q xs
    | Sum.inr h => xs (Fin.cast h.down.symm (0 : Fin 1)) ∈ D

def expansionRealize (L : FirstOrder.Language) {U : Type*} [L.Structure U]
    (D A : Set U) (φ : (L.sum unaryLanguage).Formula ↥A) : Prop :=
  letI : (L.sum unaryLanguage).Structure U := predicateExpansion L D
  φ.Realize (fun a : ↥A => a.val)

def e (L : FirstOrder.Language) {U : Type*} [L.Structure U]
    (D A : Set U) : Set (Set U) :=
  {C | ∀ φ : (L.sum unaryLanguage).Formula ↥A,
    expansionRealize L C A φ ↔ expansionRealize L D A φ}

def IsSaturated.{u, v, w} (L : FirstOrder.Language.{u, v}) (U : Type w)
    [L.Structure U] (κ : Cardinal.{w}) : Prop :=
  ∀ (A : Set U), Cardinal.mk ↥A < κ →
    ∀ (N : Type (max u v w)) [L.Structure N]
      (f : L.ElementaryEmbedding U N) (b : N),
      ∃ a : U, ∀ φ : L.Formula (Unit ⊕ ↥A),
        φ.Realize (Sum.elim (fun _ : Unit => a) (fun c : ↥A => c.val)) ↔
          φ.Realize (Sum.elim (fun _ : Unit => b) (fun c : ↥A => f c.val))

def ExternallyDefinable.{u, v, w} (L : FirstOrder.Language.{u, v}) {U : Type w}
    [L.Structure U] (D : Set U) : Prop :=
  ∃ (n : ℕ) (φ : L.Formula (Fin n ⊕ Unit))
    (N : Type (max u v w)) (s : L.Structure N),
    letI : L.Structure N := s
    ∃ (f : L.ElementaryEmbedding U N) (b : Fin n → N),
      ∀ a : U, a ∈ D ↔ φ.Realize (Sum.elim b (fun _ : Unit => f a))

theorem main :
    ∀ (L : FirstOrder.Language) (U : Type*) [L.Structure U] (κ : Cardinal),
      Cardinal.mk U = κ → κ.IsInaccessible → IsSaturated L U κ →
      ∀ D : Set U, ExternallyDefinable L D ↔
        ∃ (n : ℕ) (φ : L.Formula (Fin n ⊕ Unit)) (C : Set U),
          C ∈ e L D ∅ ∧
            ∀ F : Finset U, ∃ b : Fin n → U,
              ∀ a ∈ F, a ∈ C ↔ φ.Realize (Sum.elim b (fun _ : Unit => a)) := by
  sorry

end OMA.S_mo_179918
