import Mathlib

/-!
# Mod-`p` Galois Representations: `|GL_2(𝔽_p)|`, `|SL_2(𝔽_p)|`, and Unipotent Order `p`

Source: https://mathoverflow.net/questions/432648 (question body on finite-
coefficient Langlands correspondence for function fields: Galois representations
`π_1(X) → GL_n(𝔽̄_p)`).

This statement formalizes four exact finite-group pillars of `GL_n(𝔽_p)` and
`SL_n(𝔽_p)` governing residual mod-`p` Galois representations:

1. **Exact cardinality of `GL_2(𝔽_p)` (`(p^2 - 1)(p^2 - p)`):**
   for every prime `p`,
   `Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p)`!
2. **Exact cardinality of `SL_2(𝔽_p)` (`p(p^2 - 1)`):**
   for every prime `p`,
   `Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1)`!
3. **Exact order `p` of every nontrivial unipotent element `1 + N` (`N^2 = 0`) in `M_2(𝔽_p)`:**
   for every prime `p` and every `N : Matrix (Fin 2) (Fin 2) (ZMod p)` with
   `N ^ 2 = 0`, we have `(1 + N) ^ p = 1`, and if `N ≠ 0`, then
   **`∀ k : ℕ, 0 < k → k < p → (1 + N) ^ k ≠ 1`** (exact order `p`, the
   wild-inertia signature of mod-`p` Galois reps in characteristic `p`!)!
4. **Rank-`1` mod-`p` characters (`(ZMod p)ˣ` order `p - 1`):**
   for every prime `p` and every `u : (ZMod p)ˣ`, `u ^ (p - 1) = 1` and
   `Nat.card (ZMod p)ˣ = p - 1`.

What is not formalized: Lafforgue's global Langlands correspondence or
residual mod-`p` local systems on smooth projective curves over `𝔽_q`.

Credit: @yhay81
-/

namespace OMA.S_mo_432648

theorem main :
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p)) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) = p * (p ^ 2 - 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime] (N : Matrix (Fin 2) (Fin 2) (ZMod p)),
      N ^ 2 = 0 →
      (1 + N) ^ p = 1 ∧ (N ≠ 0 → ∀ k : ℕ, 0 < k → k < p → (1 + N) ^ k ≠ 1)) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card (ZMod p)ˣ = p - 1 ∧ ∀ u : (ZMod p)ˣ, u ^ (p - 1) = 1) := by
  sorry

end OMA.S_mo_432648
