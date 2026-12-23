import Mathlib

namespace OMA.S_mo_506247

def IsCoherentFamily (X : Type) (f : {s : Set X // s.Countable} → (X → ℕ)) : Prop :=
  (∀ s : {s : Set X // s.Countable}, Set.InjOn (f s) s.1) ∧
  (∀ s t : {s : Set X // s.Countable}, {a ∈ s.1 ∩ t.1 | f s a ≠ f t a}.Finite)

theorem main :
    ∀ (X : Type) [LinearOrder X] [WellFoundedLT X],
      (∀ x : X, {y : X | y < x}.Countable) →
      ∃ f : {s : Set X // s.Countable} → (X → ℕ), IsCoherentFamily X f := by
  sorry

end OMA.S_mo_506247
