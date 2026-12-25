import Mathlib

/-!
# Conductor Bounds and Finite Divisor Counts (Shafarevich's Theorem)

Source: https://mathoverflow.net/questions/107500 (question body on counting
abelian varieties of a given conductor; comment `[3]` confirming Faltings'
proof of the Shafarevich conjecture).

This statement formalizes four exact arithmetic/finiteness pillars underlying
conductor-bounded enumeration of elliptic curves and abelian varieties over `ℚ`:

1. **Exact finiteness of conductors supported on a finite set of primes `S`:**
   for any finite set of primes `S : Finset ℕ` and exponent bound `E : ℕ`, the
   set of natural numbers `N ≥ 1` whose prime factors all lie in `S` and whose
   `p`-adic valuations satisfy `∀ p ∈ S, padicValNat p N ≤ E` is **finite**,
   and every such `N` divides `(∏ p ∈ S, p) ^ E`!
2. **Exact divisor-count formula for a squarefree conductor `d = ∏_{p ∈ S} p`:**
   for any finite set of distinct primes `S : Finset ℕ`,
   `(∏ p ∈ S, p).divisors.card = 2 ^ S.card`!
3. **Explicit `ℚ`-elliptic-curve conductor-bound count (`N ∣ 2^8 * 3^5 * d^2`):**
   for any finite set `S : Finset ℕ` of distinct primes all `≥ 5`, setting
   `d := ∏ p ∈ S, p`, we have
   `(2 ^ 8 * 3 ^ 5 * d ^ 2).divisors.card = 9 * 6 * 3 ^ S.card`!
4. **Finite-union finiteness (Shafarevich counting step):**
   if for every conductor `N` in a finite set `C : Finset ℕ`, the set `Fiber N`
   of isomorphism classes of conductor `N` is finite, then `⋃ N ∈ C, Fiber N`
   is **finite**!

What is not formalized: Faltings' proof of the Shafarevich conjecture or
Cassels-Flynn's `72` quadratic equations for genus-`2` Jacobians in `ℙ¹⁵`.

Credit: @yhay81
-/

namespace OMA.S_mo_107500

theorem main :
    (∀ (S : Finset ℕ) (E : ℕ),
      (∀ p ∈ S, p.Prime) →
      ∀ N : ℕ, 1 ≤ N →
        (∀ q : ℕ, q.Prime → q ∣ N → q ∈ S) →
        (∀ p ∈ S, padicValNat p N ≤ E) →
        N ∣ (∏ p ∈ S, p) ^ E) ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) →
      (∏ p ∈ S, p).divisors.card = 2 ^ S.card) ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ 5 ≤ p) →
      (2 ^ 8 * 3 ^ 5 * (∏ p ∈ S, p) ^ 2).divisors.card = 9 * 6 * 3 ^ S.card) ∧
    (∀ (α : Type) (C : Finset ℕ) (Fiber : ℕ → Set α),
      (∀ N ∈ C, (Fiber N).Finite) → (⋃ N ∈ C, Fiber N).Finite) := by
  sorry

end OMA.S_mo_107500
