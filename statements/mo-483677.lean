import Mathlib

/-!
# Buzzard-Gee `L`-Algebraic vs `C`-Algebraic Shift `ρ_B` for `GL_n`

Source: https://mathoverflow.net/questions/483677 (question body recalling
Buzzard-Gee Definitions 2.3.1 and 2.3.3 distinguishing `L`-algebraic
`λ ∈ X*(T)` from `C`-algebraic `λ - ρ_B ∈ X*(T)`).

This statement formalizes the exact parity dichotomy for the half-sum of
positive roots `ρ_n(i) = ((n : ℚ) - 1 - 2 * i) / 2` (`i : Fin n`) of `GL_n`:
1. **Zero trace:** `∑ i : Fin n, ρ_n(i) = 0` for every `n : ℕ`.
2. **Integrality parity (`L`-algebraic ↔ `C`-algebraic):**
   for every `n : ℕ` with `1 ≤ n`, `(∀ i : Fin n, ∃ k : ℤ, ρ_n(i) = k) ↔ Odd n`.
   - When `n` is odd, `ρ_n ∈ ℤ^n`, so `L`-algebraic and `C`-algebraic coincide.
   - When `n` is even, every coordinate of `ρ_n` lies in `ℤ + 1/2` (so
     `L`-algebraic and `C`-algebraic differ by the half-integral twist `ρ_n`).
3. **Shift consistency:** for any `λ : Fin n → ℚ` and `n` even,
   `(∀ i, ∃ k : ℤ, λ i = k) → ∀ i, ¬ (∃ k : ℤ, λ i - ρ_n(i) = k)`.

What is not formalized: reductive group duals `{}^L G`, Satake isomorphisms, or
Buzzard-Gee's global reciprocity conjectures.

Credit: @yhay81
-/

namespace OMA.S_mo_483677

theorem main : (∀ n : ℕ, ∑ i : Fin n, (((n : ℚ) - 1 - 2 * (i : ℚ)) / 2) = 0) ∧ (∀ n : ℕ, 1 ≤ n → ((∀ i : Fin n, ∃ k : ℤ, ((n : ℚ) - 1 - 2 * (i : ℚ)) / 2 = (k : ℚ)) ↔ Odd n)) ∧ (∀ n : ℕ, Even n → ∀ i : Fin n, ∃ k : ℤ, ((n : ℚ) - 1 - 2 * (i : ℚ)) / 2 = (k : ℚ) + 1 / 2) ∧ (∀ (n : ℕ) (lam : Fin n → ℚ), Even n → 1 ≤ n → (∀ i : Fin n, ∃ k : ℤ, lam i = (k : ℚ)) → ∀ i : Fin n, ¬ ∃ k : ℤ, lam i - (((n : ℚ) - 1 - 2 * (i : ℚ)) / 2) = (k : ℚ)) := by sorry

end OMA.S_mo_483677
