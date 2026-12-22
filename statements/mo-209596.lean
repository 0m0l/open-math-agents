import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Choose.Basic

/-!
# Symmetry of binomial coefficients from the torus

Source: https://mathoverflow.net/questions/209596, question body: the `k`-th integral homology
group of the `n`-torus is `ℤ^(n choose k)`, and "Poincaré duality thus gives us a somewhat
indirect way to show that `(n choose k) = (n choose n−k)`".

Conventions: the rational cohomology ring of the `n`-torus is the exterior algebra on `n`
generators of degree 1, so its degree-`k` part is modelled here by the `k`-th exterior power
`⋀[ℚ]^k (Fin n → ℚ)`; the topological isomorphism itself is not formalized.

Stated here: for all `k ≤ n`, (1) `⋀[ℚ]^k (Fin n → ℚ)` has dimension `n choose k` (the Betti
numbers of the body), (2) the degree-`k` and degree-`(n − k)` pieces have the same dimension (the
Poincaré duality symmetry), and (3) `(n choose k) = (n choose n−k)`.

Credit: @yhay81

Not stated here: the homology of the torus and Poincaré duality themselves, and the question's
main ask (references for less obvious combinatorial results derived by Poincaré duality).
-/

namespace OMA.S_mo_209596

theorem main : ∀ n k : ℕ, k ≤ n →
    Module.finrank ℚ (⋀[ℚ]^k (Fin n → ℚ)) = n.choose k ∧
    Module.finrank ℚ (⋀[ℚ]^k (Fin n → ℚ)) = Module.finrank ℚ (⋀[ℚ]^(n - k) (Fin n → ℚ)) ∧
    n.choose k = n.choose (n - k) := by
  sorry

end OMA.S_mo_209596
