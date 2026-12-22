import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
Source: https://mathoverflow.net/questions/278607

Full second-order Separation quantifies over every external predicate on the
domain. Foundation makes membership well founded on the elements of each
internal set. Even with all the other Zermelo axioms, it need not make
membership externally well founded on the whole domain. A model with an
infinite descending chain of distinct singletons witnesses the failure.
When Foundation is omitted there is also a model with a self-membered set.
The choice axiom is in Zermelo's disjoint-family formulation.
-/

namespace OMA.S_mo_278607

/-- Extensional Zermelo set theory with full Separation and without Foundation. -/
structure SecondOrderZermelo (D : Type 1) (E : D → D → Prop) : Prop where
  extensionality : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  empty : ∃ x, ∀ z, ¬E z x
  pairing : ∀ x y, ∃ p, ∀ z, E z p ↔ z = x ∨ z = y
  union : ∀ x, ∃ u, ∀ z, E z u ↔ ∃ y, E y x ∧ E z y
  powerset : ∀ x, ∃ p, ∀ y, E y p ↔ ∀ z, E z y → E z x
  infinity : ∃ i e, (∀ z, ¬E z e) ∧ E e i ∧
    ∀ x, E x i → ∃ s, E s i ∧ ∀ z, E z s ↔ z = x ∨ E z x
  separation : ∀ (x : D) (P : D → Prop), ∃ y, ∀ z, E z y ↔ E z x ∧ P z
  choice : ∀ x,
    (∀ y, E y x → ∃ z, E z y) →
    (∀ y z, E y x → E z x → y ≠ z → ∀ a, E a y → ¬E a z) →
    ∃ c, ∀ y, E y x → ∃ a, (E a y ∧ E a c) ∧
      ∀ b, E b y ∧ E b c → b = a

/-- The first-order Foundation axiom of the membership structure. -/
def Foundation (D : Type 1) (E : D → D → Prop) : Prop :=
  ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, E z x → ¬E z y

theorem main :
    (∀ (D : Type 1) (E : D → D → Prop), SecondOrderZermelo D E →
      (Foundation D E ↔ ∀ x : D,
        WellFounded (fun y z : {y : D // E y x} => E y.val z.val))) ∧
    (∃ (D : Type 1) (E : D → D → Prop),
      SecondOrderZermelo D E ∧ Foundation D E ∧ ¬WellFounded E ∧
      ∃ f : ℕ → D, Function.Injective f ∧ ∀ n z, E z (f n) ↔ z = f (n + 1)) ∧
    (∃ (D : Type 1) (E : D → D → Prop),
      SecondOrderZermelo D E ∧ ¬Foundation D E ∧ ∃ x, ∀ z, E z x ↔ z = x) := by
  sorry

end OMA.S_mo_278607
