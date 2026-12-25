import Mathlib

/-!
Source: https://mathoverflow.net/questions/99877
Credit: @Kay0k1

Hyperelliptic involution obstruction in an integral coordinate: assuming paired Abel images sum to a fixed class, the extreme points determine the reflection and the entire projected set is symmetric. No realization theorem.
-/

namespace OMA.S_mo_99877

theorem main :
  ∀ (C : Type) (x : C → ℤ) (i : C → C) (k : ℤ),
    (∀ P, x P + x (i P) = k) → ∀ L H : C, (∀ P, x L ≤ x P ∧ x P ≤ x H) →
    k = x L + x H ∧ ∀ z, z ∈ Set.range x ↔ x L + x H - z ∈ Set.range x := by
  sorry

end OMA.S_mo_99877
