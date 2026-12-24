import Mathlib

/-!
# Euler characteristic jump and cohomology inequalities for a flag of coherent sheaves

Source: https://mathoverflow.net/questions/472823 (comment on the question, score 3).

Formalizes the exact-sequence remark from the comment explaining why, given a flag
`F_n ⊂ F_{n+1}` of coherent sheaves on a curve with quotient `O_P` (`χ(O_P) = h⁰(O_P) = 1`,
`h¹(O_P) = 0`), the induced 5-term exact sequence in cohomology

  `0 → H⁰(F_n) → H⁰(F_{n+1}) → H⁰(O_P) → H¹(F_n) → H¹(F_{n+1}) → 0`

implies:
1. `dim H⁰(F_n) ≤ dim H⁰(F_{n+1})` and `dim H⁰(F_{n+1}) ≤ dim H⁰(F_n) + 1`,
2. `dim H¹(F_{n+1}) ≤ dim H¹(F_n)` and `dim H¹(F_n) ≤ dim H¹(F_{n+1}) + 1`,
3. `χ(F_{n+1}) = χ(F_n) + 1` where `χ = dim H⁰ - dim H¹ : ℤ` (in fact either `h⁰` rises by `1`
   and `h¹` is unchanged, or `h⁰` is unchanged and `h¹` drops by `1`), and
4. consequently, for any `ℤ`-indexed sequence of finite-dimensional spaces satisfying such
   exact sequences for every `n : ℤ`, we have `χ(F_n) = n` for all `n : ℤ` if and only if
   `χ(F_0) = 0` (confirming the commenter's point that `χ(F_0) = 0` is necessary — e.g.
   `χ(F_n) = n + 1` satisfies every exact-sequence step with `χ(F_n) ≠ n`).

Notes on conventions:
- The 5-term exact sequence is formulated directly for finite-dimensional vector spaces over any
  field `k` using `Function.Injective`, `Function.Surjective`, and `LinearMap.ker = LinearMap.range`.
- This formalizes the homological-algebra core of the comment remark on `mo-472823`; it does not
  formalize Mumford's full curve/shtuka moduli construction or `H¹(O_P) = 0`.

Credit: @yhay81
-/

namespace OMA.S_mo_472823

open Module

theorem main :
    (∀ (k : Type) [Field k]
      (H0n H0s OP H1n H1s : Type)
      [AddCommGroup H0n] [Module k H0n] [FiniteDimensional k H0n]
      [AddCommGroup H0s] [Module k H0s] [FiniteDimensional k H0s]
      [AddCommGroup OP] [Module k OP] [FiniteDimensional k OP]
      [AddCommGroup H1n] [Module k H1n] [FiniteDimensional k H1n]
      [AddCommGroup H1s] [Module k H1s] [FiniteDimensional k H1s]
      (f₁ : H0n →ₗ[k] H0s) (f₂ : H0s →ₗ[k] OP) (δ : OP →ₗ[k] H1n) (f₃ : H1n →ₗ[k] H1s),
      Function.Injective f₁ →
      LinearMap.ker f₂ = LinearMap.range f₁ →
      LinearMap.ker δ = LinearMap.range f₂ →
      LinearMap.ker f₃ = LinearMap.range δ →
      Function.Surjective f₃ →
      finrank k OP = 1 →
      finrank k H0n ≤ finrank k H0s ∧
      finrank k H0s ≤ finrank k H0n + 1 ∧
      finrank k H1s ≤ finrank k H1n ∧
      finrank k H1n ≤ finrank k H1s + 1 ∧
      ((finrank k H0s : ℤ) - (finrank k H1s : ℤ)) =
        ((finrank k H0n : ℤ) - (finrank k H1n : ℤ)) + 1 ∧
      ((finrank k H0s = finrank k H0n + 1 ∧ finrank k H1s = finrank k H1n) ∨
        (finrank k H0s = finrank k H0n ∧ finrank k H1n = finrank k H1s + 1))) ∧
    (∀ (h0 h1 : ℤ → ℕ),
      (∀ n : ℤ, ((h0 (n + 1) : ℤ) - (h1 (n + 1) : ℤ)) = ((h0 n : ℤ) - (h1 n : ℤ)) + 1) →
      ((∀ n : ℤ, (h0 n : ℤ) - (h1 n : ℤ) = n) ↔ (h0 0 : ℤ) - (h1 0 : ℤ) = 0)) ∧
    (∃ (h0 h1 : ℤ → ℕ),
      (∀ n : ℤ, ((h0 (n + 1) : ℤ) - (h1 (n + 1) : ℤ)) = ((h0 n : ℤ) - (h1 n : ℤ)) + 1) ∧
      (∀ n : ℤ, (h0 n : ℤ) - (h1 n : ℤ) ≠ n)) := by
  sorry

end OMA.S_mo_472823
