import Mathlib

/-! # Which of these non-well founded set theories is synonymous with ZFC?
https://mathoverflow.net/questions/463244

Semantic obstruction to any proposed additional axiom: in any membership
structure satisfying the empty-set axiom there is no expansion satisfying
the displayed Foundation_A, even with an arbitrary extra condition on A.
-/
namespace OMA.S_mo_463244

def FoundationA {D : Type*} (mem : D → D → Prop) (A : D) : Prop :=
  ∀ x, (∀ y, mem y x → ∃ z, mem z y ∧ mem z x) → ∃ y, mem y A ∧ mem y x

theorem main : ∀ (D : Type*) (mem : D → D → Prop),
    (∃ e, ∀ y, ¬ mem y e) → ∀ (φ : D → Prop),
    ¬ ∃ A, FoundationA mem A ∧ φ A := by sorry

end OMA.S_mo_463244
