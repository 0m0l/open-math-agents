import Mathlib

/-!
# Convergence and symmetries of shifted positive-definite lattice theta functions (MathOverflow 425596)

Source: https://mathoverflow.net/questions/425596 (question body, opening display:
"$\theta_{\Lambda}^{(\mu)}(q,w_{1},\ldots,w_{n}) = \sum_{v \in \Lambda+\mu} q^{\frac{1}{2} (v,v)} w_{1}^{v_{1}}\cdots w_{n}^{v_{n}}$").

Conventions mapped to Mathlib:
- A rank-`n` lattice `Λ` with positive-definite symmetric bilinear form `(·, ·)` is modeled as
  `ℤ^n` (`Fin n → ℤ`) equipped with a positive-definite real symmetric matrix
  `B : Matrix (Fin n) (Fin n) ℝ` (`B.PosDef`), so `(x, y) = ∑ i, ∑ j, x i * B i j * y j`.
- The shift vector is `μ : Fin n → ℝ`.
- Setting `q = exp(2πi τ)` (`τ : UpperHalfPlane`, so `0 < τ.im` and `‖q‖ < 1`) and
  `w_i = exp(2πi z_i)` (`z : Fin n → ℂ`), each summand is
  `exp(πi τ * (v + μ, v + μ) + 2πi * ∑ i, (v i + μ i) * z i)`.
- We assert:
  1. Absolute summability over `v : Fin n → ℤ`.
  2. Lattice-shift invariance: `θ(μ + v₀, τ, z) = θ(μ, τ, z)` for all `v₀ : Fin n → ℤ`.
  3. Dual-lattice quasi-periodicity: if `u : Fin n → ℝ` satisfies `∀ i, ∃ k : ℤ, u i = k`
     (i.e. `u ∈ ℤ^n`), then `θ(μ, τ, z + u) = exp(2πi ∑ i, μ i * u i) * θ(μ, τ, z)`.
  4. Negation symmetry: `θ(-μ, τ, -z) = θ(μ, τ, z)`.

What is not formalized: the ADE root-lattice specialization, the modular transformation laws
of Kac-Peterson affine Lie algebra characters, or the geometric connection to Hilbert schemes.

Credit: @yhay81
-/

namespace OMA.S_mo_425596

theorem main :
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ), B.PosDef →
    ∀ (μ : Fin n → ℝ) (τ : UpperHalfPlane) (z : Fin n → ℂ),
      let qform : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j
      let term : (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℤ) → ℂ := fun μ' z' v ↦
        Complex.exp (Real.pi * Complex.I * (τ : ℂ) * (qform (fun i ↦ (v i : ℝ) + μ' i) : ℂ) +
          2 * Real.pi * Complex.I * ∑ i : Fin n, (((v i : ℝ) + μ' i : ℝ) : ℂ) * z' i)
      Summable (fun v : Fin n → ℤ ↦ ‖term μ z v‖) ∧
      (∀ v₀ : Fin n → ℤ, (∑' v : Fin n → ℤ, term (fun i ↦ μ i + (v₀ i : ℝ)) z v) =
        ∑' v : Fin n → ℤ, term μ z v) ∧
      (∀ u : Fin n → ℝ, (∀ i : Fin n, ∃ k : ℤ, u i = (k : ℝ)) →
        (∑' v : Fin n → ℤ, term μ (fun i ↦ z i + (u i : ℂ)) v) =
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin n, ((μ i * u i : ℝ) : ℂ)) *
            ∑' v : Fin n → ℤ, term μ z v) ∧
      (∑' v : Fin n → ℤ, term (fun i ↦ -μ i) (fun i ↦ -z i) v) =
        ∑' v : Fin n → ℤ, term μ z v := by
  sorry

end OMA.S_mo_425596
