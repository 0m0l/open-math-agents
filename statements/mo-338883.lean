import Mathlib

/-!
Source: https://mathoverflow.net/questions/338883
Credit: @Kay0k1

Split residue model for degree-three duality: the two complementary degree-two residue pairings give a two-sided nondegenerate signed pairing on the direct sums. Does not establish the Galois cohomology splitting or topological duality.
-/

namespace OMA.S_mo_338883

theorem main :
  ∀ (A B C D : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (p : A →+ D →+ ℚ) (q : B →+ C →+ ℚ),
    (∀ a, (∀ d, p a d = 0) → a = 0) → (∀ d, (∀ a, p a d = 0) → d = 0) →
    (∀ b, (∀ c, q b c = 0) → b = 0) → (∀ c, (∀ b, q b c = 0) → c = 0) →
    let P := fun (x : A × B) (y : C × D) => p x.1 y.2 - q x.2 y.1
    (∀ x, (∀ y, P x y = 0) → x = 0) ∧ (∀ y, (∀ x, P x y = 0) → y = 0) := by
  sorry

end OMA.S_mo_338883
