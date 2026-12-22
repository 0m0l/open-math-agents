import Mathlib

/-!
# Can we prove the epsilon theorems without the axiom of choice?
https://mathoverflow.net/questions/294723

Choice content of the witness rule: simultaneous witnesses for a finite list
of existential instances exist without choice, whereas interpreting epsilon
uniformly for arbitrary predicates yields the full indexed choice principle.
-/
namespace OMA.S_mo_294723

universe u v

theorem main :
    (∀ (n : ℕ) (A : Fin n → Type u) (P : ∀ i, A i → Prop),
      (∀ i, ∃ x, P i x) → ∃ f : ∀ i, A i, ∀ i, P i (f i)) ∧
    (∀ (ε : ∀ α : Type u, Nonempty α → (α → Prop) → α),
      (∀ (α : Type u) (hα : Nonempty α) (p : α → Prop),
        (∃ x, p x) → p (ε α hα p)) →
      ∀ (ι : Type v) (A : ι → Type u) (P : ∀ i, A i → Prop),
        (∀ i, ∃ x, P i x) → ∃ f : ∀ i, A i, ∀ i, P i (f i)) := by
  sorry

end OMA.S_mo_294723
