import Mathlib

/-!
Source: https://mathoverflow.net/questions/228131
Credit: @Kay0k1

Degreewise comparison for two real form complexes with compatible augmentations and contractions onto constants, as in a contractible noncompact model. A cochain comparison is surjective and injective modulo boundaries on cycles. No construction of PA contraction or general equivalence.
-/

namespace OMA.S_mo_228131

theorem main :
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B]
    (d : A →+ A) (δ : B →+ B) (f : A →+ B)
    (p : A →+ ℝ) (q : B →+ ℝ) (i : ℝ →+ A) (j : ℝ →+ B)
    (h : A → A) (k : B → B),
    (∀ a, d a = 0 → a - i (p a) = d (h a)) →
    (∀ b, δ b = 0 → b - j (q b) = δ (k b)) →
    (∀ r, d (i r) = 0) → (∀ r, f (i r) = j r) →
    (∀ a, q (f a) = p a) → (∀ b, q (δ b) = 0) →
    (∀ a, f (d a) = δ (f a)) →
    (∀ b, δ b = 0 → ∃ a, d a = 0 ∧ ∃ y, b - f a = δ y) ∧
    (∀ a, d a = 0 → ((∃ y, f a = δ y) ↔ ∃ x, a = d x)) := by
  sorry

end OMA.S_mo_228131
