import Mathlib

/-!
A geometric interpretation via simultaneous splitting of extensions.
In either bounded derived category let X be the isomorphism classes
and T a b c mean that there is a distinguished triangle A → B → C → A[1].
We use the presentation of K₀ on those classes modulo the triangle relations.

A family is a finite formal direct sum (no negative multiplicities).
A splitting step replaces some summands B in parallel by A ⊕ C.
Geometrically this is the split limit of extensions: scale the connecting
map C → A[1] by the parameter, taking the shifted cone. The nonzero
fibres are isomorphic and the zero fibre splits.

A virtual difference is torsion exactly when, after repetition and
adding the SAME auxiliary family, the two sides admit a common split
limit in ONE parallel step apiece. Equality of the resulting families
even matches summands. This needs no cancellation or Krull-Schmidt.
-/
namespace OMA.S_mo_23347

open FreeAbelianGroup

variable {X : Type*}

inductive Family : FreeAbelianGroup X → Prop where
  | empty : Family 0
  | single (a : X) : Family (of a)
  | sum {a b} : Family a → Family b → Family (a + b)

inductive Step (T : X → X → X → Prop) :
    FreeAbelianGroup X → FreeAbelianGroup X → Prop where
  | keep {u} : Family u → Step T u u
  | split {a b c} : T a b c → Step T (of b) (of a + of c)
  | sum {a b c d} : Step T a b → Step T c d → Step T (a + c) (b + d)

def relations (T : X → X → X → Prop) : AddSubgroup (FreeAbelianGroup X) :=
  AddSubgroup.closure {v | ∃ a b c, T a b c ∧ v = of b - (of a + of c)}

theorem main : ∀ {X : Type*} (T : X → X → X → Prop) (x y : FreeAbelianGroup X)
    (_hx : Family x) (_hy : Family y),
    (∃ n : ℕ, 0 < n ∧ n • (QuotientAddGroup.mk' (relations T)) (x - y) = 0) ↔
    ∃ n : ℕ, 0 < n ∧ ∃ u z, Family u ∧
      Step T (n • x + u) z ∧ Step T (n • y + u) z := by
  sorry

end OMA.S_mo_23347
