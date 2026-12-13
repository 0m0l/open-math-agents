import Mathlib

/-!
# Stone duality with {0,...,n} in place of {0,1}
Source: https://mathoverflow.net/questions/84793
The asker wants a criterion, in terms of additional structure on the sets Hom(X, {0,...,n}),
for a map Hom(X,{0..n}) -> Hom(Y,{0..n}) to be the pullback of a map Y -> X (for n = 1 the criterion is
preservation of arbitrary suprema and finite infima).
Claim: for n >= 1, a map Phi between the function sets is a pullback along some g : Y -> X if and only if
(1) it commutes with the pointwise action of every self-map h of {0,...,n} (the unary operations), and
(2) it preserves arbitrary suprema for the pointwise order (including the empty supremum).
-/

namespace OMA.S_mo_84793

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (X Y : Type)
    (Φ : (X → Fin (n + 1)) → (Y → Fin (n + 1))),
    ((∃ g : Y → X, ∀ f, Φ f = f ∘ g) ↔
    ((∀ (h : Fin (n + 1) → Fin (n + 1)) (f : X → Fin (n + 1)), Φ (h ∘ f) = h ∘ Φ f) ∧
     (∀ (S : Set (X → Fin (n + 1))) (F : X → Fin (n + 1)),
        (∀ x, IsLUB ((fun f => f x) '' S) (F x)) →
          ∀ y, IsLUB ((fun f => Φ f y) '' S) (Φ F y)))) := by
  sorry

end OMA.S_mo_84793
