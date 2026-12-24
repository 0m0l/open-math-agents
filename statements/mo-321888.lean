import Mathlib

/-!
Source: https://mathoverflow.net/questions/321888
Credit: @Kay0k1

Unit coalgebra over a field: compute the ordinary unnormalized Hochschild chain model of its dual algebra in scalar tensor coordinates. Alternating face sums give exactness in every positive degree. No dg comparison theorem.
-/

namespace OMA.S_mo_321888

theorem main :
  ∀ (K : Type) [Field K],
    let b := fun (n : ℕ) (x : K) => ∑ i ∈ Finset.range (n+1), (-1 : K)^i * x
    (∀ x, b 1 x = 0) ∧ (∀ n : ℕ, 0 < n → ∀ x, b n x = 0 ↔ ∃ y, b (n+1) y = x) := by
  sorry

end OMA.S_mo_321888
