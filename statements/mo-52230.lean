import Mathlib

/-!
# Weyl Spinor Contraction Identities, Pauli Matrices, and `SL(2, ℂ) → SO(1, 3)`

Source: https://mathoverflow.net/q/52230
- Question body: states the Lorentz-algebra relation `so(3,1) = su(2) + i su(2)` and Weyl
  spinor index identities `ψ χ = χ ψ`, `(ψ σ^μ χ†)† = χ σ^μ ψ†`, and the contraction
  `ε^{ab} ε^{a'b'} σ^μ_{aa'} σ^ν_{bb'}` (noted in the `[2]`/`[0]` comments to equal `-2 η^{μν}`
  in Wess-Bagger signature `(-, +, +, +)`).

What is formalized:
1. Over `ℂ`, the four Pauli matrices `σ : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ`, conjugate
   matrices `σBar`, antisymmetric spinor metric `ε = !![0, 1; -1, 0]`, and Minkowski metric
   `η = diag(-1, 1, 1, 1)` satisfy:
   - Exact contraction `∑ a b a' b', ε a b * ε a' b' * σ μ a a' * σ ν b b' = -2 * η μ ν`.
   - Hermiticity `(σ μ)ᴴ = σ μ`, trace orthogonality `tr(σ μ * σBar ν) = -2 * η μ ν`, and
     the Clifford relation `σ μ * σBar ν + σ ν * σBar μ = -2 * η μ ν • 1`.
   - Completeness `∑ μ, η μ μ * σ μ a a' * σ μ b b' = -2 * ε a b * ε a' b'`.
2. Double cover `SL(2, ℂ) → O(1, 3)`:
   - For any `v : Fin 4 → ℝ`, `det (minkowskiMat v) = -∑ μ, η μ μ * v μ ^ 2` (the exact
     Minkowski quadratic form with signature `(-, +, +, +)`).
   - For any `g ∈ SL(2, ℂ)` and Hermitian `X : Matrix (Fin 2) (Fin 2) ℂ`, `g * X * gᴴ` is
     Hermitian and satisfies `det (g * X * gᴴ) = det X`, with kernel `{1, -1}` (i.e.
     `∀ X, g * X * gᴴ = X ↔ g = 1 ∨ g = -1`).
3. Lie algebra `sl(2, ℂ)` real form: `su(2)` and `i · su(2)` form a real direct-sum
   decomposition `sl(2, ℂ) = su(2) ⊕ i su(2)` (every traceless `2 × 2` complex matrix splits
   uniquely as `A + i B` with `A, B` skew-Hermitian and traceless), and the infinitesimal
   action `X ↦ A * X + X * Aᴴ` preserves Hermiticity and annihilates the Minkowski form
   (first-order invariance `tr(adj(X) * (A * X + X * Aᴴ)) = 0`).
4. Anticommuting Weyl spinor identities (over any `Ring A` with `StarRing A` and
   `Algebra ℂ A` compatible with `star`, i.e., `StarModule ℂ A`):
   - `ψ χ = χ ψ` whenever `ψ a * χ b = -χ b * ψ a` for all `a, b : Fin 2` (with raised index
     `raise ε χ a = ∑ b, (ε a b : ℤ) • χ b`).
   - `star (∑ a b, ψ a * (σ μ a b • star (χ b))) = ∑ a b, χ a * (σ μ a b • star (ψ b))`
     (i.e. `(ψ σ^μ χ†)† = χ σ^μ ψ†`, note that reversing multiplication via `star` already
     matches the Hermitian conjugate without even needing anticommutativity of `ψ, χ†`!).

What is NOT formalized:
- Diagrammatic/box notation systems, Grassmann supermanifold construction, and Dirac/Majorana
  4-spinor notation.

Credit: @yhay81
-/

namespace OMA.S_mo_52230

open scoped Matrix ComplexConjugate

/-- Antisymmetric 2-spinor metric `ε = !![0, 1; -1, 0]`. -/
def eps2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- Minkowski metric `η = diag(-1, 1, 1, 1)` (Wess-Bagger convention). -/
def eta4 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![-1, 1, 1, 1]

/-- Pauli four-vector `σ^μ = (I, σ_1, σ_2, σ_3)`. -/
def sigma4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Conjugate Pauli four-vector `σ̄^μ = (I, -σ_1, -σ_2, -σ_3)`. -/
def sigmaBar4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, -1; -1, 0]
  | 2 => !![0, Complex.I; -Complex.I, 0]
  | 3 => !![-1, 0; 0, 1]

/-- Hermitian matrix `v_μ σ^μ` associated to a real 4-vector `v : Fin 4 → ℝ`. -/
def minkowskiMat (v : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ μ : Fin 4, (v μ : ℂ) • sigma4 μ

/-- Spinor contraction `ψ χ = ∑ a b, ε a b * ψ a * χ b` (with raised index `χ^a = ∑ b, ε a b χ b`). -/
def spinorPair {A : Type} [Ring A] [Module ℂ A] (ψ χ : Fin 2 → A) : A :=
  ∑ a : Fin 2, ∑ b : Fin 2, eps2 a b • (ψ a * χ b)

/-- Spinor-vector bilinear `ψ σ^μ χ† = ∑ a b, ψ a * (σ^μ_{ab} • star (χ b))`. -/
def spinorVec {A : Type} [Ring A] [StarRing A] [Module ℂ A]
    (μ : Fin 4) (ψ χ : Fin 2 → A) : A :=
  ∑ a : Fin 2, ∑ b : Fin 2, ψ a * (sigma4 μ a b • star (χ b))

theorem main :
    (∀ μ ν : Fin 4,
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2,
        eps2 a b * eps2 a' b' * sigma4 μ a a' * sigma4 ν b b' = -2 * eta4 μ ν) ∧
    (∀ μ : Fin 4, (sigma4 μ)ᴴ = sigma4 μ) ∧
    (∀ μ ν : Fin 4, Matrix.trace (sigma4 μ * sigmaBar4 ν) = -2 * eta4 μ ν) ∧
    (∀ μ ν : Fin 4,
      sigma4 μ * sigmaBar4 ν + sigma4 ν * sigmaBar4 μ = (-2 * eta4 μ ν) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ a a' b b' : Fin 2,
      ∑ μ : Fin 4, eta4 μ μ * sigma4 μ a a' * sigma4 μ b b' = -2 * eps2 a b * eps2 a' b') ∧
    (∀ v : Fin 4 → ℝ,
      (minkowskiMat v)ᴴ = minkowskiMat v ∧
      Matrix.det (minkowskiMat v) =
        ((v 0 : ℂ) ^ 2 - (v 1 : ℂ) ^ 2 - (v 2 : ℂ) ^ 2 - (v 3 : ℂ) ^ 2)) ∧
    (∀ g : Matrix (Fin 2) (Fin 2) ℂ, Matrix.det g = 1 →
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, Xᴴ = X →
        (g * X * gᴴ)ᴴ = g * X * gᴴ ∧ Matrix.det (g * X * gᴴ) = Matrix.det X) ∧
      ((∀ X : Matrix (Fin 2) (Fin 2) ℂ, Xᴴ = X → g * X * gᴴ = X) ↔ g = 1 ∨ g = -1)) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace A = 0 →
      (∃! p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ,
        p.1ᴴ = -p.1 ∧ Matrix.trace p.1 = 0 ∧
        p.2ᴴ = -p.2 ∧ Matrix.trace p.2 = 0 ∧
        A = p.1 + Complex.I • p.2) ∧
      (∀ X : Matrix (Fin 2) (Fin 2) ℂ, Xᴴ = X →
        (A * X + X * Aᴴ)ᴴ = A * X + X * Aᴴ ∧
        Matrix.trace (Matrix.adjugate X * (A * X + X * Aᴴ)) = 0)) ∧
    (∀ (A : Type) [Ring A] [Module ℂ A] [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
      (ψ χ : Fin 2 → A),
      (∀ a b : Fin 2, ψ a * χ b = -(χ b * ψ a)) →
      spinorPair ψ χ = spinorPair χ ψ) ∧
    (∀ (A : Type) [Ring A] [StarRing A] [Module ℂ A] [StarModule ℂ A]
      [SMulCommClass ℂ A A] [IsScalarTower ℂ A A]
      (μ : Fin 4) (ψ χ : Fin 2 → A),
      star (spinorVec μ ψ χ) = spinorVec μ χ ψ) := by
  sorry

end OMA.S_mo_52230
