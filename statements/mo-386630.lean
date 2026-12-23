import Mathlib

/-!
# Finiteness of purely imaginary eigenvalues of the linearized 3D cubic NLS operator

Source: https://mathoverflow.net/questions/386630

On $\mathbb{R}^3$, consider the non-self-adjoint matrix Schrödinger operator
$$\mathcal{H} = \begin{pmatrix} -\Delta + 1 - 2\phi^2 & -\phi^2 \\ \phi^2 & \Delta - 1 + 2\phi^2 \end{pmatrix},
\qquad D(\mathcal{H}) = H^2(\mathbb{R}^3) \times H^2(\mathbb{R}^3) \subset L^2(\mathbb{R}^3) \times L^2(\mathbb{R}^3),$$
where $\phi : \mathbb{R}^3 \to \mathbb{R}$ is smooth and exponentially decaying (in particular, the
positive radial exponentially decaying ground state of $-\Delta u + u = u^3$).
We formalize Schlag's claim (Proposition 16 of *Stable manifolds for an orbitally unstable NLS*):
there are only finitely many $\sigma \in \mathbb{R} \setminus \{0\}$ such that $\mathcal{H} f = i \sigma f$
admits a nonzero solution $f \in H^2(\mathbb{R}^3) \times H^2(\mathbb{R}^3)$.
-/

namespace OMA.S_mo_386630

open MeasureTheory
open scoped BigOperators

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Smooth compactly supported complex-valued test functions $C_c^\infty(\mathbb{R}^3, \mathbb{C})$. -/
def IsTestFun (ψ : R3 → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ

/-- `g` is the weak `j`-th partial derivative of `f` on $\mathbb{R}^3$. -/
def HasWeakPartial (f g : R3 → ℂ) (j : Fin 3) : Prop :=
  ∀ ψ : R3 → ℂ, IsTestFun ψ →
    ∫ x : R3, g x * ψ x = - ∫ x : R3, f x * fderiv ℝ ψ x (EuclideanSpace.single j (1 : ℝ))

/-- `f ∈ H^2(\mathbb{R}^3, \mathbb{C})` with weak Laplacian `lap = ∑ j, ∂_j^2 f`. -/
def MemH2WithLap (f lap : R3 → ℂ) : Prop :=
  MemLp f 2 volume ∧
  ∃ (g : Fin 3 → R3 → ℂ) (h : Fin 3 → Fin 3 → R3 → ℂ),
    (∀ j : Fin 3, MemLp (g j) 2 volume ∧ HasWeakPartial f (g j) j) ∧
    (∀ j k : Fin 3, MemLp (h j k) 2 volume ∧ HasWeakPartial (g j) (h j k) k) ∧
    lap =ᵐ[volume] fun x => ∑ j : Fin 3, h j j x

/-- `i * σ` is an eigenvalue of the matrix Schrödinger operator $\mathcal{H}$ on
$D(\mathcal{H}) = H^2(\mathbb{R}^3) \times H^2(\mathbb{R}^3) \subset L^2(\mathbb{R}^3) \times L^2(\mathbb{R}^3)$. -/
def IsImagEigenvalue (φ : R3 → ℝ) (σ : ℝ) : Prop :=
  ∃ (f₁ f₂ lap₁ lap₂ : R3 → ℂ),
    MemH2WithLap f₁ lap₁ ∧
    MemH2WithLap f₂ lap₂ ∧
    ¬ (f₁ =ᵐ[volume] 0 ∧ f₂ =ᵐ[volume] 0) ∧
    (∀ᵐ x ∂volume,
      -lap₁ x + (1 - 2 * ((φ x : ℂ) ^ 2)) * f₁ x - ((φ x : ℂ) ^ 2) * f₂ x =
        (Complex.I * (σ : ℂ)) * f₁ x) ∧
    (∀ᵐ x ∂volume,
      lap₂ x + (-1 + 2 * ((φ x : ℂ) ^ 2)) * f₂ x + ((φ x : ℂ) ^ 2) * f₁ x =
        (Complex.I * (σ : ℂ)) * f₂ x)

/-- For every smooth exponentially decaying real potential $\phi : \mathbb{R}^3 \to \mathbb{R}$,
there are only finitely many $\sigma \in \mathbb{R} \setminus \{0\}$ such that $i \sigma$ is an
eigenvalue of $\mathcal{H}$ on $H^2(\mathbb{R}^3) \times H^2(\mathbb{R}^3)$. -/
theorem main :
    ∀ (φ : R3 → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ →
      (∃ C > 0, ∃ c > 0, ∀ x : R3, |φ x| ≤ C * Real.exp (-c * ‖x‖)) →
      Set.Finite { σ : ℝ | σ ≠ 0 ∧ IsImagEigenvalue φ σ } := by
  sorry

end OMA.S_mo_386630
