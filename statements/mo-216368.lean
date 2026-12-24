import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Quaternion
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt

open Matrix

namespace OMA.S_mo_216368

/-- The Lorentzian quadratic form $Q(x) = x_0^2 - \sum_{i=1}^n x_i^2$ on $\mathbb{R}^{n+1}$. -/
def minkowskiForm (n : Nat) (x : Fin (n + 1) → ℝ) : ℝ :=
  (x 0) ^ 2 - ∑ i : Fin n, (x i.succ) ^ 2

/-- The open forward Lorentz (light) cone $\Lambda_n \subset \mathbb{R}^{n+1}$. -/
def IsLorentzCone (n : Nat) (x : Fin (n + 1) → ℝ) : Prop :=
  0 < x 0 ∧ 0 < minkowskiForm n x

/-- Orthochronous Lorentz transformations $O^+(1, n)$ preserving the Minkowski form and the
forward time direction. -/
def IsOrthochronousLorentz (n : Nat) (L : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) : Prop :=
  (∀ x, minkowskiForm n (L x) = minkowskiForm n x) ∧ 0 < L (Pi.single 0 1) 0

/-- Complex Hermitian positive definite $n \times n$ matrices $\operatorname{Herm}_n^+(\mathbb{C})$. -/
def IsHermPosDefC {n : Nat} (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ v : Fin n → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ A.mulVec v).re

/-- Quaternionic Hermitian positive definite $n \times n$ matrices
$\operatorname{Herm}_n^+(\mathbb{H})$. -/
def IsHermPosDefH {n : Nat} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) : Prop :=
  A.IsHermitian ∧ ∀ v : Fin n → Quaternion ℝ, v ≠ 0 → 0 < (star v ⬝ᵥ A.mulVec v).re

/-- Automorphism groups of the classical indecomposable symmetric cones:
1. For the Lorentz cone $\Lambda_n$ ($n \ge 2$), $\operatorname{Aut}(\Lambda_n) \cong
   \mathbb{R}_{>0} \times O^+(1, n)$ via unique factorization $T = \lambda L$.
2. For real symmetric positive definite matrices $\operatorname{Sym}_n^+(\mathbb{R})$,
   congruence $X \mapsto g X g^T$ gives an action of $\operatorname{GL}_n(\mathbb{R})$ with
   exact kernel $\{\pm I_n\}$, realizing $\operatorname{GL}_n(\mathbb{R}) / \{\pm I_n\}$.
3. For complex Hermitian positive definite matrices $\operatorname{Herm}_n^+(\mathbb{C})$,
   congruence $X \mapsto g X g^*$ gives an action of $\operatorname{GL}_n(\mathbb{C})$ with
   exact kernel $S^1 \cdot I_n$, while matrix transpose $X \mapsto X^T$ is a cone automorphism
   outside this congruence image for all $n \ge 2$, yielding the $\mathbb{Z}/2$ outer component.
4. For quaternionic Hermitian positive definite matrices $\operatorname{Herm}_n^+(\mathbb{H})$,
   congruence $X \mapsto g X g^*$ gives an action of $\operatorname{GL}_n(\mathbb{H})$ with
   exact kernel $\{\pm I_n\}$ for all $n \ge 2$, realizing
   $\operatorname{GL}_n(\mathbb{H}) / \{\pm I_n\}$. -/
theorem main :
    (∀ (n : Nat),
      ∀ (T : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
        (∀ x, IsLorentzCone n x ↔ IsLorentzCone n (T x)) ↔
          ∃! p : ℝ × ((Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)),
            0 < p.1 ∧ IsOrthochronousLorentz n p.2 ∧
            ∀ x, T x = p.1 • p.2 x) ∧
    (∀ (n : Nat),
      (∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ) (X : Matrix (Fin n) (Fin n) ℝ),
        X.PosDef ↔ (g.1 * X * g.1ᵀ).PosDef) ∧
      (∀ (g : (Matrix (Fin n) (Fin n) ℝ)ˣ),
        (∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef → g.1 * X * g.1ᵀ = X) ↔
          g = 1 ∨ g = -1)) ∧
    (∀ (n : Nat),
      (∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ) (X : Matrix (Fin n) (Fin n) ℂ),
        IsHermPosDefC X ↔ IsHermPosDefC (g.1 * X * g.1ᴴ)) ∧
      (∀ (g : (Matrix (Fin n) (Fin n) ℂ)ˣ),
        (∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X * g.1ᴴ = X) ↔
          ∃ u : ℂ, Complex.normSq u = 1 ∧ g.1 = u • (1 : Matrix (Fin n) (Fin n) ℂ)) ∧
      (∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X ↔ IsHermPosDefC Xᵀ) ∧
      (2 ≤ n → ¬ ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ,
        ∀ X : Matrix (Fin n) (Fin n) ℂ, IsHermPosDefC X → g.1 * X * g.1ᴴ = Xᵀ)) ∧
    (∀ (n : Nat),
      (∀ (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ)
          (X : Matrix (Fin n) (Fin n) (Quaternion ℝ)),
        IsHermPosDefH X ↔ IsHermPosDefH (g.1 * X * g.1ᴴ)) ∧
      (2 ≤ n → ∀ (g : (Matrix (Fin n) (Fin n) (Quaternion ℝ))ˣ),
        (∀ X : Matrix (Fin n) (Fin n) (Quaternion ℝ), IsHermPosDefH X → g.1 * X * g.1ᴴ = X) ↔
          g = 1 ∨ g = -1)) := by
  sorry

end OMA.S_mo_216368
