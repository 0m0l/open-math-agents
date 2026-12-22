import Mathlib

/-!
# Formalization of MathOverflow 87050 (Disproof)

Source: https://mathoverflow.net/questions/87050
Title: Linearization of singular foliation in the plane

Let $\beta = a(x,y)\,dx + b(x,y)\,dy$ be a smooth $1$-form on $\mathbb{R}^2$ with a singularity
at $(0,0)$ (so $a(0,0) = b(0,0) = 0$) such that $d\beta(0,0) \neq 0$, the linearization matrix
$$A = \begin{pmatrix} \partial_x b(0,0) & \partial_y b(0,0) \\ -\partial_x a(0,0) & -\partial_y a(0,0) \end{pmatrix}$$
has nonzero determinant, and $A$ has no purely imaginary eigenvalues. The question asks whether
there always exists a local smooth diffeomorphism around $(0,0)$ mapping the singular foliation
defined by $\ker \beta$ onto the linearized foliation defined by $\ker \beta_{\mathrm{lin}}$.
The answer is negative (due to resonance obstructions).
-/

namespace OMA.S_mo_87050

open scoped ContDiff

/-- The $2 \times 2$ linearization matrix at $(0,0)$ of the vector field $X = b\,\partial_x - a\,\partial_y$
spanning $\ker(a\,dx + b\,dy)$. -/
noncomputable def linMatrix (a b : ℝ × ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![fderiv ℝ b (0, 0) (1, 0), fderiv ℝ b (0, 0) (0, 1);
     -fderiv ℝ a (0, 0) (1, 0), -fderiv ℝ a (0, 0) (0, 1)]

/-- Every complex eigenvalue of `A` has nonzero real part (in particular, `A` has no purely
imaginary eigenvalues and no zero eigenvalue). -/
def HasNoPurelyImaginaryEigenvalue (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ μ : ℂ, (Matrix.of fun i j : Fin 2 => (algebraMap ℝ ℂ (A i j)) - (if i = j then μ else 0)).det = 0 →
    μ.re ≠ 0

/-- `Φ` is a local smooth ($C^\infty$) diffeomorphism around `(0, 0)` mapping the distribution
`ker(a dx + b dy)` onto the linearized distribution `ker(a_lin dx + b_lin dy)`. -/
def IsLocalFoliationDiffeo (a b : ℝ × ℝ → ℝ) (Φ : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ U V : Set (ℝ × ℝ), IsOpen U ∧ IsOpen V ∧ (0, 0) ∈ U ∧
    ContDiffOn ℝ ∞ Φ U ∧
    (∃ Ψ : ℝ × ℝ → ℝ × ℝ, ContDiffOn ℝ ∞ Ψ V ∧
      (∀ p ∈ U, Φ p ∈ V ∧ Ψ (Φ p) = p) ∧
      (∀ q ∈ V, Ψ q ∈ U ∧ Φ (Ψ q) = q)) ∧
    ∀ p ∈ U, ∀ w : ℝ × ℝ,
      a p * w.1 + b p * w.2 = 0 ↔
        fderiv ℝ a (0, 0) (Φ p) * (fderiv ℝ Φ p w).1 +
          fderiv ℝ b (0, 0) (Φ p) * (fderiv ℝ Φ p w).2 = 0

/-- Even when `a` and `b` are smooth, vanish at `(0,0)`, `dβ(0,0) ≠ 0`, `det(linMatrix a b) ≠ 0`,
and `linMatrix a b` has no purely imaginary eigenvalues, a local smooth diffeomorphism linearizing
the foliation need not exist. -/
theorem main :
    ¬ (∀ (a b : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ a →
      ContDiff ℝ ∞ b →
      a (0, 0) = 0 →
      b (0, 0) = 0 →
      (linMatrix a b).det ≠ 0 →
      fderiv ℝ b (0, 0) (1, 0) - fderiv ℝ a (0, 0) (0, 1) ≠ 0 →
      HasNoPurelyImaginaryEigenvalue (linMatrix a b) →
      ∃ Φ : ℝ × ℝ → ℝ × ℝ, IsLocalFoliationDiffeo a b Φ) := by
  sorry

end OMA.S_mo_87050
