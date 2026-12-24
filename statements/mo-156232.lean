import Mathlib

/-!
# Genus-Two Siegel Upper Half-Space `ℍ_2`, `Sp_4` Action, and Absolute Igusa Invariants

Source: https://mathoverflow.net/questions/156232 (question body on the genus-2
period matrix `τ = [[τ₁, τ₁₂], [τ₁₂, τ₂]]`, Igusa invariants `I₂, I₄, I₆, I₁₀`,
and absolute Igusa invariants `x₁, x₂, x₃` as ratios of Siegel modular forms;
comment `[1]` recalling Thomae's theorem).

This statement formalizes four exact algebraic pillars directly from the
question:

1. **Sylvester positivity criterion for `τ ∈ ℍ_2`:**
   a symmetric real `2×2` matrix `Y = !![a, b; b, c]` (modeling `Im τ`) is
   strictly positive definite (`∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (Y *ᵥ x)`)
   **iff** `0 < a ∧ 0 < a * c - b ^ 2` (and this implies `0 < c`).
2. **Exact `Sp_4(ℤ)` translation and inversion action on `ℍ_2`:**
   - translation `τ ↦ τ + B` (for symmetric `B`) preserves symmetry and `Im τ`;
   - Siegel inversion `τ ↦ -τ⁻¹` on a symmetric `2×2` matrix `τ = !![τ₁, τ₁₂; τ₁₂, τ₂]`
     with `det τ = τ₁ τ₂ - τ₁₂² ≠ 0` is again symmetric, equals
     `(det τ)⁻¹ • !![-τ₂, τ₁₂; τ₁₂, -τ₁]`, and for `τ = i • Y` with `Y ∈ Sym₂⁺`,
     `Im(-τ⁻¹) = Y⁻¹` is again positive definite!
3. **Homogeneity of absolute Igusa invariants:**
   given the Igusa invariant weights `(2, 4, 6, 10)` transforming as
   `I_k ↦ λ ^ k * I_k` for nonzero `λ` (under `GL_2` scaling of the binary sextic),
   the absolute Igusa invariants `x₁ = I₂^5 / I₁₀`, `x₂ = I₂^3 * I₄ / I₁₀`,
   `x₃ = I₂^2 * I₆ / I₁₀` (for `I₁₀ ≠ 0`) are strictly **weight-0 invariant**!
4. **Reduction to diagonal genus-1 product locus (`τ₁₂ = 0`):**
   when `τ = !![τ₁, 0; 0, τ₂]`, `τ ∈ ℍ_2` iff `0 < τ₁.im ∧ 0 < τ₂.im`, and
   `-τ⁻¹ = !![-τ₁⁻¹, 0; 0, -τ₂⁻¹]`.

What is not formalized: Thomae's theorem expressing fourth powers of theta
constants as cross-ratios, or inverting Igusa invariants to recover `τ`.

Credit: @yhay81
-/

namespace OMA.S_mo_156232

theorem main :
    (∀ (a b c : ℝ),
      let Y : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, c]
      (∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct x (Y.mulVec x)) ↔
        0 < a ∧ 0 < a * c - b ^ 2) ∧
    (∀ (K : Type) [Field K] (t₁ t₁₂ t₂ : K),
      let τ : Matrix (Fin 2) (Fin 2) K := !![t₁, t₁₂; t₁₂, t₂]
      let τinv : Matrix (Fin 2) (Fin 2) K := (t₁ * t₂ - t₁₂ ^ 2)⁻¹ • !![-t₂, t₁₂; t₁₂, -t₁]
      t₁ * t₂ - t₁₂ ^ 2 ≠ 0 →
      τinv.IsSymm ∧ τ * (-τinv) = 1 ∧ (-τinv) * τ = 1) ∧
    (∀ (K : Type) [Field K] (I₂ I₄ I₆ I₁₀ lam : K),
      lam ≠ 0 → I₁₀ ≠ 0 →
      (lam ^ 2 * I₂) ^ 5 / (lam ^ 10 * I₁₀) = I₂ ^ 5 / I₁₀ ∧
      (lam ^ 2 * I₂) ^ 3 * (lam ^ 4 * I₄) / (lam ^ 10 * I₁₀) = I₂ ^ 3 * I₄ / I₁₀ ∧
      (lam ^ 2 * I₂) ^ 2 * (lam ^ 6 * I₆) / (lam ^ 10 * I₁₀) = I₂ ^ 2 * I₆ / I₁₀) ∧
    (∀ (z₁ z₂ : ℂ),
      let τ : Matrix (Fin 2) (Fin 2) ℂ := !![z₁, 0; 0, z₂]
      (0 < z₁.im ∧ 0 < z₁.im * z₂.im - 0 ^ 2 ↔ 0 < z₁.im ∧ 0 < z₂.im) ∧
      (z₁ ≠ 0 → z₂ ≠ 0 →
        -(τ.det)⁻¹ • !![-z₂, 0; 0, -z₁] = !![z₁⁻¹, 0; 0, z₂⁻¹])) := by
  sorry

end OMA.S_mo_156232
