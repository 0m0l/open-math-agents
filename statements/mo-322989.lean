import Mathlib

/-!
# Tame Inertia Relations and Special Unipotent `GL_2(k)` Representations (`l ≠ p`)

Source: https://mathoverflow.net/questions/322989 (question body on Diamond's
classification of local mod `p` representations `G_{ℚ_l} → GL_2(k)` for `l ≠ p`
into families `P, S, V, H`).

This statement formalizes three exact algebraic pillars of the tame-inertia
and special (`S`) family:
1. **Iterated tame-inertia relation:** in any group `G`, if
   `φ * τ * φ⁻¹ = τ ^ l` for `l : ℕ`, then for every `m : ℕ`,
   `φ ^ m * τ * (φ ^ m)⁻¹ = τ ^ (l ^ m)`.
2. **Powers and order of unipotent matrices in char `p`:** over any field `k`
   of prime characteristic `p` (`CharP k p`) and any `b ∈ k` with `b ≠ 0`,
   the unipotent matrix `U = !![1, b; 0, 1]` satisfies
   `U ^ m = !![1, (m : k) * b; 0, 1]` for all `m : ℕ`, `U ^ p = 1`, and
   `U ^ m ≠ 1` for all `0 < m < p` (exact order `p`).
3. **Frobenius eigenvalue ratio in the special family `S`:** over any field `k`,
   if `!![α, 0; 0, δ]` and `!![α⁻¹, 0; 0, δ⁻¹]` (`α ≠ 0`, `δ ≠ 0`) conjugate
   `!![1, b; 0, 1]` (`b ≠ 0`) to `!![1, l * b; 0, 1]`, then `α = l * δ`.

What is not formalized: the full classification of `G_{ℚ_l} → GL_2(k)` into
families `P, S, V, H` or higher-rank generalizations to `GL_n` / `GSp_{2n}`.

Credit: @yhay81
-/

namespace OMA.S_mo_322989

theorem main : (∀ (G : Type) [Group G] (φ τ : G) (l : ℕ), φ * τ * φ⁻¹ = τ ^ l → ∀ m : ℕ, φ ^ m * τ * (φ ^ m)⁻¹ = τ ^ (l ^ m)) ∧ (∀ (k : Type) [Field k] (p : ℕ) [CharP k p] (b : k), Nat.Prime p → b ≠ 0 → let U : Matrix (Fin 2) (Fin 2) k := !![1, b; 0, 1]; (∀ m : ℕ, U ^ m = !![1, (m : k) * b; 0, 1]) ∧ U ^ p = 1 ∧ (∀ m : ℕ, 0 < m → m < p → U ^ m ≠ 1)) ∧ (∀ (k : Type) [Field k] (α δ b l : k), α ≠ 0 → δ ≠ 0 → b ≠ 0 → (!![α, 0; 0, δ] : Matrix (Fin 2) (Fin 2) k) * !![1, b; 0, 1] * !![α⁻¹, 0; 0, δ⁻¹] = !![1, l * b; 0, 1] → α = l * δ) := by sorry

end OMA.S_mo_322989
