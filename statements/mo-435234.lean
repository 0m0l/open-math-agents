import Mathlib

/-!
# Cogdell's `GL_n` Eisenstein Series: `GL_n`-Invariance, Central Character, and Determinant Cocycle

Source: https://mathoverflow.net/questions/435234 (question body recalling
Cogdell's Proposition 5.4 Eisenstein series
`E(g, s; Φ, η) = |det g|^s ∫_{kˣ \ 𝔸ˣ} η(a) |a|^{ns} ∑_{ξ ∈ k^n \ {0}} Φ(a ξ g) dˣa`).

This statement formalizes four exact algebraic/analytic pillars of Cogdell's
`GL_n` Eisenstein series formula:

1. **Exact `GL_n(K)` bijection on nonzero row vectors `K^n \ {0}`:**
   for any field `K`, any `n : ℕ`, and any `γ : GL (Fin n) K`, right matrix
   multiplication `ξ ↦ Matrix.vecMul ξ γ` defines a bijection on
   `{ξ : Fin n → K // ξ ≠ 0}` — giving left `GL_n(K)`-invariance of the inner
   sum `∑_{ξ ∈ K^n \ {0}} Φ(a • vecMul ξ g)`!
2. **Exact central-character equivariance on the finite-sum `GL_n` Eisenstein model:**
   for any finite field `K`, any `n : ℕ`, any `Φ : (Fin n → K) → ℂ`, and any
   character `η : Kˣ →* ℂˣ`, setting
   `E(g) := ∑ a : Kˣ, (η a : ℂ) * ∑ ξ : {v : Fin n → K // v ≠ 0}, Φ ((a : K) • Matrix.vecMul ξ.1 (g : Matrix (Fin n) (Fin n) K))`:
   - **Left `GL_n(K)`-invariance:** `∀ γ g : GL (Fin n) K, E (γ * g) = E g`!
   - **Central character equivariance:** `∀ u : Kˣ, ∀ g : GL (Fin n) K, E (scalarGL u * g) = (η u : ℂ)⁻¹ * E g`!
3. **Exact complex determinant-factor cocycle `|det(g₁ g₂)|^s = |det g₁|^s * |det g₂|^s`:**
   for any `n : ℕ`, any `g₁, g₂ : Matrix (Fin n) (Fin n) ℝ` with `det g₁ ≠ 0`,
   `det g₂ ≠ 0`, and any `s : ℂ`,
   `((|((g₁ * g₂).det)| : ℝ) : ℂ) ^ s = ((|g₁.det| : ℝ) : ℂ) ^ s * ((|g₂.det| : ℝ) : ℂ) ^ s`!
4. **Central scaling of `|det(u • 1)|^s * |u|^{-ns} = 1`:**
   for any `u : ℝ` with `u ≠ 0`, any `n : ℕ`, and any `s : ℂ`,
   `((|(u • (1 : Matrix (Fin n) (Fin n) ℝ)).det| : ℝ) : ℂ) ^ s = (((|u| : ℝ) : ℂ) ^ (n : ℕ)) ^ s`!

What is not formalized: limit Fréchet topologies on smooth automorphic forms
or adelic integration over `kˣ \ 𝔸ˣ`.

Credit: @yhay81
-/

namespace OMA.S_mo_435234

/-- Scalar matrix `u • I_n` as an element of `GL_n(K)`. -/
def scalarGL {K : Type} [Field K] (n : ℕ) (u : Kˣ) : Matrix.GeneralLinearGroup (Fin n) K :=
  ⟨(u : K) • 1, (↑u⁻¹ : K) • 1,
    by rw [smul_mul_smul_comm, mul_one, Units.mul_inv, one_smul],
    by rw [smul_mul_smul_comm, mul_one, Units.inv_mul, one_smul]⟩

/-- Finite-field analogue of the inner Cogdell Eisenstein sum. -/
def eisSum {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    (Φ : (Fin n → K) → ℂ) (η : Kˣ →* ℂˣ)
    (g : Matrix.GeneralLinearGroup (Fin n) K) : ℂ :=
  ∑ a : Kˣ, (η a : ℂ) *
    ∑ ξ : {v : Fin n → K // v ≠ 0},
      Φ ((a : K) • Matrix.vecMul ξ.1 (g : Matrix (Fin n) (Fin n) K))

theorem main :
    (∀ (K : Type) [Field K] (n : ℕ) (γ : Matrix.GeneralLinearGroup (Fin n) K),
      Function.Bijective (fun ξ : {v : Fin n → K // v ≠ 0} ↦
        (⟨Matrix.vecMul ξ.1 (γ : Matrix (Fin n) (Fin n) K), fun h0 ↦
          ξ.2 (by
            have h1 := congrArg (fun v ↦ Matrix.vecMul v (↑γ⁻¹ : Matrix (Fin n) (Fin n) K)) h0
            rw [Matrix.vecMul_vecMul, show (γ : Matrix (Fin n) (Fin n) K) * ↑γ⁻¹ = 1 from by
              simpa using congrArg Units.val (mul_inv_cancel γ),
              Matrix.vecMul_one, Matrix.zero_vecMul] at h1
            exact h1)⟩ : {v : Fin n → K // v ≠ 0}))) ∧
    (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) (Φ : (Fin n → K) → ℂ) (η : Kˣ →* ℂˣ),
      (∀ γ g : Matrix.GeneralLinearGroup (Fin n) K, eisSum Φ η (γ * g) = eisSum Φ η g) ∧
      (∀ (u : Kˣ) (g : Matrix.GeneralLinearGroup (Fin n) K),
        eisSum Φ η (scalarGL n u * g) = (η u : ℂ)⁻¹ * eisSum Φ η g)) ∧
    (∀ (n : ℕ) (g₁ g₂ : Matrix (Fin n) (Fin n) ℝ) (s : ℂ),
      ((|(g₁ * g₂).det| : ℝ) : ℂ) ^ s =
        ((|g₁.det| : ℝ) : ℂ) ^ s * ((|g₂.det| : ℝ) : ℂ) ^ s) ∧
    (∀ (n : ℕ) (u : ℝ) (s : ℂ),
      ((|(u • (1 : Matrix (Fin n) (Fin n) ℝ)).det| : ℝ) : ℂ) ^ s =
        ((|u| : ℝ) : ℂ) ^ ((n : ℂ) * s)) := by
  sorry

end OMA.S_mo_435234
