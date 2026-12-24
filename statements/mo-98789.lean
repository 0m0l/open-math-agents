import Mathlib

/-!
# Smoothness vs non-smoothness of eigenvalues for 1-parameter and 2-parameter symmetric matrices (and varying-radius 1D Dirichlet Laplacian)

Source: https://mathoverflow.net/q/98789 (answer with score 2 on 1-parameter vs multi-parameter
symmetric matrix families `S(ε)`, and comment [0] on a ball with varying radius).

The question asks whether eigenvalues and eigenfunctions of the Dirichlet Laplacian on a
smoothly perturbed bounded domain can be ordered smoothly in the perturbation parameter `ε`
and space variables. Answer (score 2) notes the Kato/Rellich dichotomy: for a smooth
1-parameter symmetric matrix `S(ε)` eigenvalues can be chosen smoothly, whereas for two or
more parameters eigenvalues need not be smooth (even differentiable) unless they remain simple.
Comment [0] mentions the model case of a ball with varying radius.

We formalize four exact results:
1. 2-parameter non-differentiability: the smooth real symmetric family
   `S₂(x, y) = [[x, y], [y, -x]]` has determinant-root condition `λ² = x² + y²`, and no
   function `λ : ℝ × ℝ → ℝ` satisfying `det (S₂(p.1, p.2) - λ p • 1) = 0` everywhere is
   Fréchet differentiable at `(0, 0)`.
2. 1-parameter smooth crossing: `S₁(t) = [[t, 0], [0, -t]]` is real symmetric and smooth,
   and despite eigenvalue collision at `t = 0`, admits smooth eigenvalue functions `t` and `-t`
   with constant orthonormal eigenvectors `e₀, e₁`.
3. 1-parameter simple eigenvalues: for any smooth `a, b, c : ℝ → ℝ` with positive
   discriminant `(a t - c t)² + 4 (b t)² > 0` everywhere, the symmetric matrix
   `S(t) = [[a t, b t], [b t, c t]]` admits two distinct `C^∞` eigenvalue functions
   `λ±(t) = (a t + c t ± √((a t - c t)² + 4 (b t)²)) / 2` covering all its eigenvalues.
4. Varying-radius 1D Dirichlet Laplacian: for any smooth `R : ℝ → ℝ` with `∀ ε, 0 < R ε` and
   every `k ≥ 1`, `λ_k(ε) = (k π / R ε)²` and `φ_k(ε, x) = √(2 / R ε) sin(k π x / R ε)`
   are jointly `C^∞`, satisfy `-φ_k'' = λ_k φ_k`, vanish at `0` and `R ε`, and have unit `L²`
   norm on `[0, R ε]`.

What is not stated: the Lyapunov–Schmidt reduction from PDE domain perturbations to `S(ε)`,
higher-dimensional balls, or Kato's general analytic Rellich theorem for `n × n` matrices.

Credit: @yhay81
-/

namespace OMA.S_mo_98789

open scoped Matrix

theorem main :
    let S₂ : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun x y => Matrix.of ![![x, y], ![y, -x]]
    let S₁ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t => Matrix.of ![![t, 0], ![0, -t]]
    let Sgen : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun a b c t => Matrix.of ![![a t, b t], ![b t, c t]]
    -- 1. Smooth 2-parameter symmetric family with no eigenvalue selection differentiable at (0, 0).
    ((∀ x y : ℝ, (S₂ x y).IsHermitian) ∧
      (∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => S₂ p.1 p.2 i j)) ∧
      (∀ x y μ : ℝ, (S₂ x y - μ • 1).det = 0 ↔ μ ^ 2 = x ^ 2 + y ^ 2) ∧
      ¬ ∃ lam : ℝ × ℝ → ℝ,
        DifferentiableAt ℝ lam (0, 0) ∧
        ∀ p : ℝ × ℝ, (S₂ p.1 p.2 - lam p • 1).det = 0) ∧
    -- 2. Smooth 1-parameter crossing family with smooth eigenvalue ordering and orthonormal eigenvectors.
    ((∀ t : ℝ, (S₁ t).IsHermitian) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => -t) ∧
      (∀ t : ℝ,
        (S₁ t).mulVec ![1, 0] = t • ![1, 0] ∧
        (S₁ t).mulVec ![0, 1] = (-t) • ![0, 1] ∧
        (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 0 ∧
        (![1, 0] : Fin 2 → ℝ) ⬝ᵥ ![1, 0] = 1 ∧
        (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1)) ∧
    -- 3. Smooth 1-parameter symmetric 2×2 family with simple eigenvalues has C^∞ distinct eigenvalues.
    (∀ a b c : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) a → ContDiff ℝ (⊤ : ℕ∞) b → ContDiff ℝ (⊤ : ℕ∞) c →
      (∀ t : ℝ, 0 < (a t - c t) ^ 2 + 4 * (b t) ^ 2) →
      ∃ l₁ l₂ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) l₁ ∧ ContDiff ℝ (⊤ : ℕ∞) l₂ ∧
        (∀ t : ℝ, l₁ t < l₂ t) ∧
        (∀ t μ : ℝ, (Sgen a b c t - μ • 1).det = 0 ↔ μ = l₁ t ∨ μ = l₂ t)) ∧
    -- 4. Varying-radius 1D Dirichlet Laplacian has jointly C^∞ normalized eigenpairs.
    (∀ (R : ℝ → ℝ) (k : ℕ),
      ContDiff ℝ (⊤ : ℕ∞) R → (∀ ε : ℝ, 0 < R ε) → 1 ≤ k →
      let lam : ℝ → ℝ := fun ε => ((k : ℝ) * Real.pi / R ε) ^ 2
      let phi : ℝ × ℝ → ℝ := fun p =>
        Real.sqrt (2 / R p.1) * Real.sin ((k : ℝ) * Real.pi * p.2 / R p.1)
      ContDiff ℝ (⊤ : ℕ∞) lam ∧
      ContDiff ℝ (⊤ : ℕ∞) phi ∧
      (∀ ε : ℝ,
        phi (ε, 0) = 0 ∧
        phi (ε, R ε) = 0 ∧
        (∀ x : ℝ, -deriv (deriv (fun y => phi (ε, y))) x = lam ε * phi (ε, x)) ∧
        (∫ x in (0 : ℝ)..R ε, (phi (ε, x)) ^ 2) = 1)) := by
  sorry

end OMA.S_mo_98789
