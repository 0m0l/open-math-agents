import Mathlib

/-!
# Ribet Level-Raising Condition and Taylor-Wiles Primes Ruling Out Steinberg

Source: https://mathoverflow.net/questions/134169 (question body defining a
Taylor-Wiles prime `ν` with `ρ̄_f(Frob_ν)` having distinct eigenvalues `α ≠ β`;
comment `[2]` noting that Taylor-Wiles primes are chosen to violate Ribet's
level-raising conditions, ruling out Steinberg local components!).

This statement formalizes four exact algebraic pillars directly from the
question and comment `[2]`:

1. **Exact characterization of Steinberg Frobenius eigenvalues (`Ribet level-raising`):**
   over any field `K` and any `α, β, q, ε : K`, the characteristic-polynomial
   equations `α + β = ε * (q + 1)` and `α * β = ε ^ 2 * q` hold **iff**
   `(α = ε ∧ β = ε * q) ∨ (α = ε * q ∧ β = ε)`.
   (For unramified twist `ε ∈ {±1}`, `ε^2 = 1`, giving `α + β = ±(q + 1)` and `α * β = q`!)
2. **Taylor-Wiles primes (`q ≡ 1 mod p`, `α ≠ β`) rule out Steinberg-ness:**
   in any field `K` where `q = 1`, the level-raising conditions
   `α + β = ε * (q + 1)` and `α * β = ε ^ 2 * q` force **`α = ε ∧ β = ε`**
   (hence **`α = β`**!), contradicting the Taylor-Wiles hypothesis `α ≠ β`!
3. **Steinberg eigenvalue ratio:**
   whenever `α + β = ε * (q + 1)`, `α * β = ε ^ 2 * q`, and `α ≠ β`, we must
   have **`q ≠ 1`** and (if `ε ≠ 0`) **`α = q * β ∨ β = q * α`**.
4. **Modulo-`p` congruence specialization (`ZMod p`):**
   for any prime `p` and natural number `q` with `q ≡ 1 [MOD p]`, `(q : ZMod p) = 1`,
   so no distinct pair `α ≠ β` in `ZMod p` satisfies Ribet's level-raising
   condition `α + β = ε * ((q : ZMod p) + 1) ∧ α * β = (q : ZMod p)` for `ε = ±1`!

What is not formalized: Jacquet-Langlands correspondence, totally definite
quaternion algebras over totally real fields, or Taylor-Wiles patching.

Credit: @yhay81
-/

namespace OMA.S_mo_134169

theorem main :
    (∀ (K : Type) [Field K] (α β q ε : K),
      (α + β = ε * (q + 1) ∧ α * β = ε ^ 2 * q) ↔
      ((α = ε ∧ β = ε * q) ∨ (α = ε * q ∧ β = ε))) ∧
    (∀ (K : Type) [Field K] (α β ε : K),
      α + β = ε * (1 + 1) → α * β = ε ^ 2 * 1 → α = ε ∧ β = ε ∧ α = β) ∧
    (∀ (K : Type) [Field K] (α β q ε : K),
      α + β = ε * (q + 1) → α * β = ε ^ 2 * q → α ≠ β →
      q ≠ 1 ∧ (α = q * β ∨ β = q * α)) ∧
    (∀ (p q : ℕ) [Fact p.Prime], q ≡ 1 [MOD p] →
      ∀ (α β ε : ZMod p), (ε = 1 ∨ ε = -1) → α ≠ β →
      ¬ (α + β = ε * ((q : ZMod p) + 1) ∧ α * β = (q : ZMod p))) := by
  sorry

end OMA.S_mo_134169
