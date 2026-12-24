import Mathlib.Logic.Basic

/-!
# Cech Closure Functions and the Axiom of Choice (MO 361038)

Formalization from first principles of the structural theory of surjective
Cech closure functions in MathOverflow 361038 (Cech functions and the axiom
of choice), working without the Axiom of Choice:

1. Redundancy of phi(empty) = empty and fixation of all finite sets:
   any extensive, finitely additive, surjective map phi : P(E) -> P(E)
   is automatically a Cech closure function (phi(empty) = empty), is monotone,
   fixes every finite subset of E, and hence no finite type admits a nontrivial
   surjective Cech closure function.
2. Kuratowski and injectivity obstructions: no surjective nontrivial Cech
   closure function on any type E can be idempotent (Kuratowski closure) or
   injective.
3. Strict super-Frechet filter on omega: every nontrivial surjective Cech
   closure function on Nat induces a proper filter G_a on Nat that contains
   every cofinite set and strictly extends the Frechet filter.
4. Infinite strictly descending preimage tower: under Dependent Choice, every
   non-fixed set X (phi(X) != X) of a surjective Cech closure function on Nat
   generates an infinite strictly descending chain X_0 > X_1 > X_2 > ... of
   infinite subsets with phi(X_{n+1}) = X_n.
5. Essentiality of surjectivity: without surjectivity, an explicit choiceless
   nontrivial idempotent Cech closure function exists on Nat (the cofinite
   closure).
-/

namespace OMA.S_mo_361038

universe u

/-- Law of Excluded Middle. -/
def LEM : Prop :=
  ∀ P : Prop, P ∨ ¬ P

/-- Principle of Dependent Choice at universe 0. -/
def DependentChoice0 : Prop :=
  ∀ (α : Type 0) (R : α → α → Prop),
    (∀ a : α, ∃ b : α, R a b) →
    ∀ a₀ : α, ∃ f : Nat → α, f 0 = a₀ ∧ ∀ n : Nat, R (f n) (f (n + 1))

/-- Subset inclusion on P(E) = (E -> Prop). -/
def SubSet {E : Type u} (X Y : E → Prop) : Prop :=
  ∀ a : E, X a → Y a

/-- Empty subset of E. -/
def emptySet {E : Type u} : E → Prop :=
  fun _ => False

/-- Universal subset of E. -/
def univSet {E : Type u} : E → Prop :=
  fun _ => True

/-- Binary union of subsets of E. -/
def unionSet {E : Type u} (X Y : E → Prop) : E → Prop :=
  fun a => X a ∨ Y a

/-- Binary intersection of subsets of E. -/
def interSet {E : Type u} (X Y : E → Prop) : E → Prop :=
  fun a => X a ∧ Y a

/-- A subset X of E is finite iff it is enumerated by a finite List E. -/
def IsFiniteSet {E : Type u} (X : E → Prop) : Prop :=
  ∃ L : List E, ∀ a : E, X a ↔ a ∈ L

/-- A type E is finite iff all its elements appear in a single List E. -/
def IsFiniteType (E : Type u) : Prop :=
  ∃ L : List E, ∀ a : E, a ∈ L

/-- Conditions (i)-(iii): Cech closure function on E. -/
def IsCechClosure {E : Type u} (φ : (E → Prop) → (E → Prop)) : Prop :=
  (∀ X : E → Prop, SubSet X (φ X)) ∧
  φ emptySet = emptySet ∧
  (∀ X Y : E → Prop, φ (unionSet X Y) = unionSet (φ X) (φ Y))

/-- Conditions (i), (iii), (iv): surjective Cech closure (deliberately omitting (ii)
    so its redundancy is proved). -/
def IsSurjectiveCech {E : Type u} (φ : (E → Prop) → (E → Prop)) : Prop :=
  (∀ X : E → Prop, SubSet X (φ X)) ∧
  (∀ X Y : E → Prop, φ (unionSet X Y) = unionSet (φ X) (φ Y)) ∧
  (∀ Y : E → Prop, ∃ X : E → Prop, φ X = Y)

/-- Condition (v): φ is not the identity map on P(E). -/
def IsNontrivial {E : Type u} (φ : (E → Prop) → (E → Prop)) : Prop :=
  ∃ X : E → Prop, φ X ≠ X

/-- A proper filter on Nat. -/
def IsProperFilter (F : (Nat → Prop) → Prop) : Prop :=
  ¬ F emptySet ∧
  F univSet ∧
  (∀ X Y : Nat → Prop, SubSet X Y → F X → F Y) ∧
  (∀ X Y : Nat → Prop, F X → F Y → F (interSet X Y))

/-- Cofinite subsets of Nat (the Frechet filter). -/
def IsCofinite (X : Nat → Prop) : Prop :=
  IsFiniteSet (fun n : Nat => ¬ X n)

/-- Main theorem of MO 361038:
    (1) Redundancy of (ii), monotonicity, fixation of all finite sets, and
        non-existence on finite types;
    (2) Kuratowski (idempotence) and injectivity obstructions;
    (3) Every nontrivial surjective Cech closure on Nat induces a proper filter
        strictly extending the Frechet filter;
    (4) Under DC0, every non-fixed set generates an infinite strictly descending
        chain of infinite preimages;
    (5) Without surjectivity, a nontrivial idempotent Cech closure exists on Nat. -/
theorem main :
    (LEM → ∀ (E : Type u) (φ : (E → Prop) → (E → Prop)),
      IsSurjectiveCech φ →
      IsCechClosure φ ∧
      (∀ X Y : E → Prop, SubSet X Y → SubSet (φ X) (φ Y)) ∧
      (∀ F : E → Prop, IsFiniteSet F → φ F = F) ∧
      (IsFiniteType E → ¬ IsNontrivial φ)) ∧
    (LEM → ∀ (E : Type u) (φ : (E → Prop) → (E → Prop)),
      IsSurjectiveCech φ → IsNontrivial φ →
      (¬ ∀ X : E → Prop, φ (φ X) = φ X) ∧
      (¬ Function.Injective φ)) ∧
    (LEM → ∀ (φ : (Nat → Prop) → (Nat → Prop)),
      IsSurjectiveCech φ → IsNontrivial φ →
      ∃ F : (Nat → Prop) → Prop,
        IsProperFilter F ∧
        (∀ X : Nat → Prop, IsCofinite X → F X) ∧
        (∃ X : Nat → Prop, F X ∧ ¬ IsCofinite X)) ∧
    (DependentChoice0 → LEM → ∀ (φ : (Nat → Prop) → (Nat → Prop)),
      IsSurjectiveCech φ →
      ∀ X₀ : Nat → Prop, φ X₀ ≠ X₀ →
        ∃ seq : Nat → (Nat → Prop),
          seq 0 = X₀ ∧
          (∀ n : Nat, φ (seq (n + 1)) = seq n) ∧
          (∀ n : Nat, SubSet (seq (n + 1)) (seq n) ∧ seq (n + 1) ≠ seq n) ∧
          (∀ n : Nat, ¬ IsFiniteSet (seq n))) ∧
    (LEM → ∃ φ : (Nat → Prop) → (Nat → Prop),
      IsCechClosure φ ∧
      IsNontrivial φ ∧
      (∀ X : Nat → Prop, φ (φ X) = φ X)) := by
  sorry

end OMA.S_mo_361038
