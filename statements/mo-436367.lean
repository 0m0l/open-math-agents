import Mathlib
/-!
Source: https://mathoverflow.net/questions/436367
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Conditional diagonal criterion for the union of transitive enumerable subclasses. Assume a constructible diagonal set coding those indices of transitive inner domains which omit their own numeral, and closure under taking predecessor sets and strict extendibility of each such domain. The diagonal set escapes the union, which itself cannot be enumerable. The two closure/coding hypotheses are explicit and are not derived for E-recursion.
-/

namespace OMA.S_mo_436367
theorem main :
    ∀ (V : Type) (r : V → V → Prop) (L : Set V) (D : ℕ → Set V)
      (num : ℕ → V) (d : V),
    let tr := fun A : Set V => ∀ x ∈ A, ∀ y, r y x → y ∈ A
    let good := fun n => D n ⊆ L ∧ tr (D n)
    let U : Set V := {x | ∃ n, good n ∧ x ∈ D n}
    d ∈ L →
    (∀ n, r (num n) d ↔ good n ∧ num n ∉ D n) →
    (∀ n x, good n → x ∈ D n → ∃ k, good k ∧ ∀ y, y ∈ D k ↔ r y x) →
    (∀ n, good n → ∃ x ∈ L, x ∉ D n ∧ ∃ k, good k ∧ x ∈ D k) →
    d ∉ U ∧ U ⊂ L ∧ ∀ n, U ≠ D n := by
  sorry
end OMA.S_mo_436367
