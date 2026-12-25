import Mathlib

/-!
# Parity of Hard Lefschetz, Consecutive-Degree Euler Cancellation, and `GSp_{2n}` Dimensions

Source: https://mathoverflow.net/questions/485170 (question body asking whether
a discrete automorphic representation `π_f` can occur in both Betti cohomology
degrees `i` and `i + 1` of a Shimura variety `Sh_K(G, X)`, contrasting Hard
Lefschetz relating `H^i` and `H^{i+2}`, and focusing on `G = GSp_{2n}`).

This statement formalizes three exact structural pillars:
1. **Hard Lefschetz preserves parity:** for any complex dimension `d : ℕ` and
   degree `i : ℕ` with `i ≤ 2 * d`, `((2 * d - i : ℕ) : ℤ) ≡ (i : ℤ) [ZMOD 2]`
   (and hence `(2 * d - i) ≠ i + 1`).
2. **Euler characteristic cancellation for consecutive degrees:** if a
   multiplicity function `b : Fin (m + 1) → ℕ` vanishes outside `{i, i + 1}`
   with `b i = b (i + 1)`, then `∑ j, (-1)^(j : ℕ) * (b j : ℤ) = 0`.
3. **Siegel upper half-space dimension and `GSp_2 = GL_2`:** `2 ∣ n * (n + 1)`
   with `n * (n + 1) / 2 = 1` for `n = 1` (Shimura/modular curves) and `3` for
   `n = 2` (`GSp_4` Siegel threefolds), and every `2 × 2` matrix `A` over a
   commutative ring `R` preserves `J = !![0, 1; -1, 0]` up to multiplier
   `A.det` (`Aᵀ * J * A = A.det • J`).

What is not formalized: Betti cohomology of Shimura varieties, discrete
automorphic representations, or the classification of cohomological `GSp_4` reps.

Credit: @yhay81
-/

namespace OMA.S_mo_485170

theorem main : (∀ (d i : ℕ), i ≤ 2 * d → ((2 * d - i : ℕ) : ℤ) ≡ (i : ℤ) [ZMOD 2] ∧ 2 * d - i ≠ i + 1) ∧ (∀ (m : ℕ) (i : ℕ) (hi : i + 1 ≤ m) (b : Fin (m + 1) → ℕ), (∀ j : Fin (m + 1), j.val ≠ i → j.val ≠ i + 1 → b j = 0) → b ⟨i, by omega⟩ = b ⟨i + 1, by omega⟩ → (∑ j : Fin (m + 1), (-1 : ℤ) ^ j.val * (b j : ℤ)) = 0) ∧ ((∀ n : ℕ, 2 ∣ n * (n + 1)) ∧ 1 * 2 / 2 = 1 ∧ 2 * 3 / 2 = 3 ∧ ∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R), A.transpose * !![0, 1; -1, 0] * A = A.det • !![0, 1; -1, 0]) := by sorry

end OMA.S_mo_485170
