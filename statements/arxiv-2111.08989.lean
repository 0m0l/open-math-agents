import Mathlib

/-!
# Anisotropic-to-Isotropic Helmholtz Transformation for Layered Orthotropic Media

Source: https://arxiv.org/abs/2111.08989 (Wang–Lu–Zheng, "Wave scattering in layered orthotropic
media I: a stable PML and a high-accuracy boundary integral equation method", Section 2,
equations `eq:Hhel`, `eq:Mpm`, `eq:qpm`, Remarks `rem:src` and `rem:Q`, and Section 3.1
interface normal-derivative scaling).

This statement formalizes the exact 2D matrix algebra and PDE coordinate transformation:
1. **Explicit 2×2 symmetric positive-definite square root and inverse square root**:
   For any real symmetric positive-definite `2 × 2` matrix `ε = [[ε₁₁, ε₁₂], [ε₁₂, ε₂₂]]`
   (`ε₁₁ > 0`, `det ε > 0`), the normalized matrix `M = (det ε)⁻¹ ε` is symmetric positive
   definite, and there exists an explicit symmetric positive-definite matrix
   `A = M^{-1/2} = [[a₁₁, a₁₂], [a₁₂, a₂₂]]` satisfying `A² = M⁻¹`, `a₁₁ > 0`, and `det A > 0`
   (so `α := √(a₁₁² + a₁₂²) > 0`).
2. **Upper-triangular orthogonalization (`eq:qpm`, `rem:Q`)**:
   Defining `Q = α⁻¹ [[a₁₁, a₁₂], [-a₁₂, a₁₁]]` and `T = Q A`:
   - `Q ∈ SO(2)` (`Qᵀ Q = 1`, `Q Qᵀ = 1`, `det Q = 1`).
   - `T` is upper triangular (`T 1 0 = 0`) with strictly positive diagonal entries
     `T 0 0 = α > 0` and `T 1 1 = det A / α > 0`, hence `T` maps the interface `{x₂ = 0}`
     bijectively onto `{X₂ = 0}` and preserves both open half-planes `{±x₂ > 0}`.
   - For EVERY orthogonal matrix `R ∈ O(2)` (`R Rᵀ = 1`), the transition matrix `S = R A`
     satisfies `Sᵀ S = M⁻¹` and `S M Sᵀ = 1` (Remark `rem:Q`).
   - For every `c > 0`, `c • T` is upper triangular and satisfies `(c • T) M (c • T)ᵀ = c² • 1`.
3. **Exact transformation of the anisotropic Helmholtz equation (`eq:Hhel`, `rem:src`, `rem:Q`)**:
   For every `C²` function `U : ℝ × ℝ → ℂ` and every orthogonal `R ∈ O(2)`, setting `S = R A`
   and `u(x₁, x₂) = U(S (x₁, x₂))`, at every point `x = (x₁, x₂) ∈ ℝ²`:
   - `M 0 0 * ∂₁₁ u(x) + 2 * M 0 1 * ∂₁₂ u(x) + M 1 1 * ∂₂₂ u(x) + k₀² * u(x) = ∂₁₁ U(S x) + ∂₂₂ U(S x) + k₀² * U(S x)`
     (so `u` solves the anisotropic Helmholtz equation `∇·(M ∇u) + k₀² u = 0` iff `U` solves
     the isotropic Helmholtz equation `Δ_X U + k₀² U = 0`).
4. **Exact conormal derivative scaling across the interface `{x₂ = 0}`**:
   For `T = Q A` and `u(x) = U(T x)`, the downward conormal derivative `ν · M ∇u` with
   `ν = (0, -1)` satisfies:
   `-(M 1 0 * ∂₁ u(x) + M 1 1 * ∂₂ u(x)) = (α / det A) * (-∂₂ U(T x))`.

Not stated:
- Asymptotic Green's function expansion (Lemma `lem:asym:G`), PML analytic continuation, and
  numerical discretization convergence are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2111_08989

/-- First partial derivative `∂₁ f(x₁, x₂)` of a function `f : ℝ × ℝ → ℂ`. -/
noncomputable def p1 (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun t : ℝ => f (t, p.2)) p.1

/-- Second partial derivative `∂₂ f(x₁, x₂)` of a function `f : ℝ × ℝ → ℂ`. -/
noncomputable def p2 (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun t : ℝ => f (p.1, t)) p.2

/-- Apply a `2 × 2` real matrix to a point `p ∈ ℝ × ℝ`. -/
def matAct (S : Matrix (Fin 2) (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (S 0 0 * p.1 + S 0 1 * p.2, S 1 0 * p.1 + S 1 1 * p.2)

/-- The canonical upper-triangularizing rotation `Q` from equation `eq:qpm`. -/
noncomputable def qRot (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let α := Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2)
  Matrix.of ![![A 0 0 / α, A 0 1 / α], ![-A 0 1 / α, A 0 0 / α]]

/-- Anisotropic Helmholtz operator `∇ · (M ∇u) + k₀² u` for constant symmetric `M`. -/
noncomputable def anisoHelmholtz (M : Matrix (Fin 2) (Fin 2) ℝ) (k0 : ℂ)
    (u : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (M 0 0 : ℂ) * p1 (p1 u) p +
  2 * (M 0 1 : ℂ) * p1 (p2 u) p +
  (M 1 1 : ℂ) * p2 (p2 u) p +
  k0 ^ 2 * u p

/-- Isotropic Helmholtz operator `Δ_X U + k₀² U`. -/
noncomputable def isoHelmholtz (k0 : ℂ) (U : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  p1 (p1 U) p + p2 (p2 U) p + k0 ^ 2 * U p

/-- Exact `2 × 2` SPD square root, `SO(2)` upper-triangularization, Remark `rem:Q`,
    anisotropic-to-isotropic Helmholtz PDE transformation (`rem:src`), and interface
    conormal derivative scaling for layered orthotropic media (arXiv:2111.08989). -/
theorem main :
    ∀ ε : Matrix (Fin 2) (Fin 2) ℝ,
      ε.transpose = ε → 0 < ε 0 0 → 0 < ε.det →
      let M := ε.det⁻¹ • ε
      M.transpose = M ∧ 0 < M 0 0 ∧ 0 < M.det ∧
      ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
        A.transpose = A ∧
        0 < A 0 0 ∧
        0 < A.det ∧
        A * A = M⁻¹ ∧
        let α := Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2)
        let Q := qRot A
        let T := Q * A
        0 < α ∧
        Q.transpose * Q = 1 ∧
        Q * Q.transpose = 1 ∧
        Q.det = 1 ∧
        T 1 0 = 0 ∧
        T 0 0 = α ∧
        T 1 1 = A.det / α ∧
        0 < T 0 0 ∧
        0 < T 1 1 ∧
        (∀ p : ℝ × ℝ, (matAct T p).2 = 0 ↔ p.2 = 0) ∧
        (∀ p : ℝ × ℝ, 0 < (matAct T p).2 ↔ 0 < p.2) ∧
        (∀ p : ℝ × ℝ, (matAct T p).2 < 0 ↔ p.2 < 0) ∧
        (∀ c : ℝ, 0 < c → (c • T) 1 0 = 0 ∧ (c • T) * M * (c • T).transpose = (c ^ 2) • 1) ∧
        (∀ R : Matrix (Fin 2) (Fin 2) ℝ, R * R.transpose = 1 →
          let S := R * A
          S.transpose * S = M⁻¹ ∧
          S * M * S.transpose = 1 ∧
          (∀ (k0 : ℂ) (U : ℝ × ℝ → ℂ), ContDiff ℝ 2 U →
            ∀ p : ℝ × ℝ,
              anisoHelmholtz M k0 (fun x => U (matAct S x)) p =
                isoHelmholtz k0 U (matAct S p))) ∧
        (∀ U : ℝ × ℝ → ℂ, Differentiable ℝ U →
          ∀ p : ℝ × ℝ,
            let u := fun x => U (matAct T x);
            -((M 1 0 : ℂ) * p1 u p + (M 1 1 : ℂ) * p2 u p) =
              ((α / A.det : ℝ) : ℂ) * (-p2 U (matAct T p))) := by
  sorry

end OMA.S_arxiv_2111_08989
