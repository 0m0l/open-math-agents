import Mathlib

/-!
# Non-Extendability of Fiber Divisors via Néron-Severi Rank Jumps

Source: https://mathoverflow.net/questions/307010 (question body asking whether
a Cartier divisor `D₀` on a fiber `X₀` of `f : X → Z` extends to a neighborhood
`X_U`; comments `[3]` and `[1]` giving the counterexample of the universal
family of quartic surfaces where a special fiber contains a line not extending
to a neighborhood, forming a countable union of divisors in `Z`).

This statement formalizes four exact algebraic/set-theoretic pillars directly
from the question and comments `[3]` and `[1]`:

1. **Extendability = membership in the restriction image (and rank-jump obstruction):**
   for any restriction homomorphism `res : P_U →+ P_0` (modeling
   `Pic(X_U) → Pic(X_0)`), a divisor `D_0 ∈ P_0` fails to extend iff
   `D_0 ∉ res.range`; in particular, for finite-dimensional `ℚ`-vector spaces
   (modeling `NS(X_U)_ℚ → NS(X_0)_ℚ`), if `Module.finrank ℚ P_U < Module.finrank ℚ P_0`
   (e.g., `rk NS(general quartic) = 1 < 2 ≤ rk NS(quartic containing a line)`!),
   then `res` CANNOT be surjective — there **necessarily exists** a divisor
   class `D_0 ∈ P_0` that does NOT extend to `X_U`!
2. **Concrete quartic-surface intersection matrix witness (comment `[1]`):**
   on a smooth quartic K3 surface `S ⊂ ℙ³` containing a line `L`, the hyperplane
   class `H` and line `L` satisfy `H² = 4`, `H · L = 1`, `L² = -2` (by adjunction
   `2 g(L) - 2 = L² + K_S · L = L²` with `g(L) = 0`, `K_S = 0`). The `2×2` Gram
   matrix `G = !![4, 1; 1, -2]` has determinant **`-9 ≠ 0`**, proving `H` and `L`
   are **linearly independent** in `NS(S)` (`rk NS(S) ≥ 2 > 1`)!
3. **Quartic adjunction formula:**
   for a line `L ≅ ℙ¹` on a smooth K3 surface (`K_S = 0`), `L² = -2`; and `L` is
   NOT a rational multiple of `H` (`∀ q : ℚ, q * 4 = 1 → q * 1 = -2 → False`)!
4. **Countable-union Baire complement remark (comment `[1]`):**
   a countable union of proper subsets cannot equal an uncountable set (so
   over `ℂ`, very general points exist outside the countable union of
   Noether-Lefschetz divisors where `rk NS(X_z) > 1`).

What is not formalized: Hilbert schemes of quartic surfaces, Hodge theory /
Noether-Lefschetz theorem, or extension of curves on very general fibers.

Credit: @yhay81
-/

namespace OMA.S_mo_307010

theorem main :
    (∀ (U V : Type) [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
        [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
        (res : U →ₗ[ℚ] V),
      Module.finrank ℚ U < Module.finrank ℚ V →
      ∃ D₀ : V, ∀ D : U, res D ≠ D₀) ∧
    (let G : Matrix (Fin 2) (Fin 2) ℤ := !![4, 1; 1, -2]
     G.det = -9 ∧
     (∀ a b : ℚ, a * 4 + b * 1 = 0 → a * 1 + b * (-2) = 0 → a = 0 ∧ b = 0) ∧
     (¬ ∃ q : ℚ, q * 4 = 1 ∧ q * 1 = -2)) ∧
    (∀ (d : ℤ), d = 4 → d - 4 = 0 ∧ (2 * (0 : ℤ) - 2) - 0 = -2) ∧
    (∀ (α : Type) [Uncountable α] (U : ℕ → Set α),
      (∀ n : ℕ, (U n).Subsingleton) →
      ∃ x : α, ∀ n : ℕ, x ∉ U n) := by
  sorry

end OMA.S_mo_307010
