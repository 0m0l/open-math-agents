import Mathlib

/-!
Source: https://mathoverflow.net/questions/304493
Credit: @Kay0k1

Cotangent tangent-space model over any field, including nonarchimedean fields. The canonical evaluation pairing is alternating and nondegenerate on a vector space with separating dual. No rigid sheaf construction.
-/

namespace OMA.S_mo_304493

theorem main :
  ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
    (∀ x : V, (∀ f : V →ₗ[K] K, f x = 0) → x = 0) →
    let w := fun a b : V × (V →ₗ[K] K) => b.2 a.1 - a.2 b.1
    (∀ a, w a a = 0) ∧ (∀ a, (∀ b, w a b = 0) → a = 0) := by
  sorry

end OMA.S_mo_304493
