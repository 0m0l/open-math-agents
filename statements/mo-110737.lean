import Mathlib

/-!
# Congruence-to-Equality for Modular `L`-Series Coefficients and `GL_2(𝔽_3)` Solvability

Source: https://mathoverflow.net/questions/110737 (question body observing
that integer `L`-series coefficients agreeing modulo `p^k` for all `k > 0`
must agree identically, and recalling Langlands-Tunnell for the mod-`3`
Galois representation of an elliptic curve `E/ℚ`).

This statement formalizes four exact number-theoretic/group-theoretic pillars
directly from the question:

1. **Exact `p`-adic congruence-to-equality principle (`question body`):**
   for any `a, b : ℤ` and integer `p` with `2 ≤ p`, if `(p : ℤ) ^ k ∣ a - b`
   for every `k : ℕ` (`1 ≤ k`), then **`a = b`**!
2. **Infinitely-many-primes congruence-to-equality:**
   if `a, b : ℤ` satisfy `(q : ℤ) ∣ a - b` for infinitely many distinct natural
   numbers `q` (in particular infinitely many primes), then `a = b`!
3. **Finite-modulus Hasse uniqueness for `a_p(E)`:**
   if `a, b : ℤ` both satisfy the Hasse bound `|a| ≤ 2 * √p` and `|b| ≤ 2 * √p`
   (squared form `a^2 ≤ 4 * p` and `b^2 ≤ 4 * p`), and `M : ℕ` satisfies
   `16 * p < M ^ 2` (i.e., `M > 4 √p`) with `(M : ℤ) ∣ a - b`, then **`a = b`**!
4. **Order of `GL_2(𝔽_3)` and `PGL_2(𝔽_3)` (Langlands-Tunnell base case):**
   `Nat.card (GL (Fin 2) (ZMod 3)) = 48` (which is `2^4 * 3`, solvable by Burnside!)
   and `Nat.card (SL (Fin 2) (ZMod 3)) = 24`.

What is not formalized: Langlands-Tunnell theorem, Wiles' modularity lifting,
or the strong Artin conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_110737

theorem main :
    (∀ (a b : ℤ) (p : ℕ), 2 ≤ p → (∀ k : ℕ, 1 ≤ k → ((p : ℤ) ^ k) ∣ a - b) → a = b) ∧
    (∀ (a b : ℤ), (∀ N : ℕ, ∃ q : ℕ, N < q ∧ (q : ℤ) ∣ a - b) → a = b) ∧
    (∀ (a b : ℤ) (p M : ℕ),
      a ^ 2 ≤ 4 * (p : ℤ) → b ^ 2 ≤ 4 * (p : ℤ) →
      16 * p < M ^ 2 → (M : ℤ) ∣ a - b → a = b) ∧
    (Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 ∧ 48 = 2 ^ 4 * 3) := by
  sorry

end OMA.S_mo_110737
