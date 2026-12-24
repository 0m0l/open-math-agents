import Mathlib

/-!
# Supersingular Elliptic Curve Criterion `p ∣ a_p ↔ a_p = 0` for `p ≥ 5`

Source: https://mathoverflow.net/questions/112607 (question body asking for a
polynomial-time algorithm to construct a non-CM supersingular elliptic curve
over `𝔽_p`).

This statement formalizes four exact number-theoretic pillars characterizing
supersingular elliptic curves over `𝔽_p`:

1. **Hasse-Deuring equivalence `p ∣ a_p ↔ a_p = 0` for all `p ≥ 5`:**
   for any `p : ℕ` with `5 ≤ p` and any `a : ℤ` satisfying the Hasse bound
   `a ^ 2 ≤ 4 * (p : ℤ)`, **`(p : ℤ) ∣ a ↔ a = 0`**!
   (Equivalently, `#E(𝔽_p) ≡ 1 (mod p) ↔ #E(𝔽_p) = p + 1`!)
2. **Exact sharpness at `p = 2` and `p = 3` (counterexamples!):**
   - at `p = 2`, `a = 2` satisfies `a ^ 2 ≤ 4 * 2` and `2 ∣ a` yet `a ≠ 0`,
   - at `p = 3`, `a = 3` satisfies `a ^ 2 ≤ 4 * 3` and `3 ∣ a` yet `a ≠ 0`!
   (Explaining why `p ≥ 5` is strictly necessary for `p ∣ a_p ↔ a_p = 0`!)
3. **Supersingular Frobenius characteristic polynomial (`a_p = 0`):**
   for `a = 0`, the roots `α, β ∈ ℂ` of `X ^ 2 + p = 0` are `± i √p`,
   satisfying `α + β = 0`, `α * β = p`, `‖α‖ = ‖β‖ = √p`, AND `α ^ 2 = -p`
   (so `Frob_p^2 = [-p]`, making `End(E)` an order in a quaternion algebra!).
4. **Hasse-Deuring point-count parity (`#E(𝔽_p) ≡ 1 mod p ↔ p ∣ a_p`):**
   for `a = p + 1 - N`, `(p : ℤ) ∣ a ↔ (N : ℤ) ≡ 1 [ZMOD p]`!

What is not formalized: Deuring's lifting theorem, Elkies' theorem on
infinitely many supersingular primes, or polynomial-time algorithms for
supersingular curves.

Credit: @yhay81
-/

namespace OMA.S_mo_112607

theorem main :
    (∀ (p : ℕ), 5 ≤ p → ∀ (a : ℤ),
      a ^ 2 ≤ 4 * (p : ℤ) → ((p : ℤ) ∣ a ↔ a = 0)) ∧
    ((∃ a : ℤ, a ^ 2 ≤ 4 * (2 : ℤ) ∧ (2 : ℤ) ∣ a ∧ a ≠ 0) ∧
     (∃ a : ℤ, a ^ 2 ≤ 4 * (3 : ℤ) ∧ (3 : ℤ) ∣ a ∧ a ≠ 0)) ∧
    (∀ (p : ℕ), ∃ α β : ℂ,
      α + β = 0 ∧ α * β = (p : ℂ) ∧ α ^ 2 = -(p : ℂ) ∧ β ^ 2 = -(p : ℂ) ∧
      ‖α‖ = Real.sqrt p ∧ ‖β‖ = Real.sqrt p) ∧
    (∀ (p : ℕ) (N : ℤ),
      (p : ℤ) ∣ ((p : ℤ) + 1 - N) ↔ N ≡ 1 [ZMOD (p : ℤ)]) := by
  sorry

end OMA.S_mo_112607
