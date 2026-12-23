import Mathlib

/-!
Formal statement of the physics problem rank-four-ppt-white-noise:
White-noise robustness of rank-four three-qubit PPT states
https://lefttosolve.com/physics/p/rank-four-ppt-white-noise

Let $H = (\mathbb{C}^2)^{\otimes 3}$ with the computational product basis indexed by
$i \in \{0, 1\}^3$. For a matrix $\rho$ on $H$ and $r \in \{1, 2, 3\}$, define its
partial transpose on qubit $r$ by
$\rho^{\Gamma_r}_{i,j} = \rho_{i[r \leftarrow j_r],\, j[r \leftarrow i_r]}$.
A density matrix is PPT across all three cuts if $\rho$ and each $\rho^{\Gamma_r}$
are Hermitian positive semidefinite and $\operatorname{Tr}(\rho) = 1$.

A matrix is fully separable if it is a finite convex combination of projectors
$|a \otimes b \otimes c\rangle\langle a \otimes b \otimes c|$ with
$a, b, c \in \mathbb{C}^2$ unit vectors. For $0 \le \lambda \le 1$, mix in white
noise by forming $(1 - \lambda)\rho + \lambda I_8 / 8$.

Question: For every PPT density matrix $\rho$ on $H$ of rank exactly four, is
$(1 - \lambda_0)\rho + \lambda_0 I_8 / 8$ fully separable at
$\lambda_0 = 1 - 1/\sqrt{2}$?

`main` states the affirmative answer. A proof of it (`OMA.solution`) answers yes; a proof of its
negation (`OMA.disproof`) answers no.

Written by @tarnhold (https://github.com/lefttosolve2/open-math-agents/pull/218067).
-/

namespace OMA.S_rank_four_ppt_white_noise

open scoped Matrix ComplexOrder

/-- Computational product basis index $i \in \{0, 1\}^3$ for $(\mathbb{C}^2)^{\otimes 3}$. -/
abbrev Qubit3 := Fin 3 → Fin 2

/-- Partial transpose of a three-qubit matrix $\rho$ on qubit $r \in \mathrm{Fin}\, 3$:
$\rho^{\Gamma_r}_{i,j} = \rho_{i[r \leftarrow j_r],\, j[r \leftarrow i_r]}$. -/
def partialTranspose (r : Fin 3) (ρ : Matrix Qubit3 Qubit3 ℂ) :
    Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun i j => ρ (Function.update i r (j r)) (Function.update j r (i r))

/-- A three-qubit density matrix is PPT across all three single-qubit cuts if $\rho$
and each $\rho^{\Gamma_r}$ are Hermitian positive semidefinite and $\operatorname{Tr}(\rho) = 1$. -/
def IsPPTDensityMatrix (ρ : Matrix Qubit3 Qubit3 ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧ ∀ r : Fin 3, (partialTranspose r ρ).PosSemidef

/-- A unit vector in $\mathbb{C}^2$ under the standard inner product. -/
def IsUnitVec2 (v : Fin 2 → ℂ) : Prop :=
  ∑ k : Fin 2, ‖v k‖ ^ 2 = 1

/-- The pure product state $|a \otimes b \otimes c\rangle$ on $(\mathbb{C}^2)^{\otimes 3}$. -/
def productVec (a b c : Fin 2 → ℂ) : Qubit3 → ℂ :=
  fun i => a (i 0) * b (i 1) * c (i 2)

/-- The rank-one projector $|a \otimes b \otimes c\rangle\langle a \otimes b \otimes c|$. -/
def productProjector (a b c : Fin 2 → ℂ) : Matrix Qubit3 Qubit3 ℂ :=
  Matrix.of fun i j => productVec a b c i * star (productVec a b c j)

/-- The set of pure three-qubit product state projectors
$|a \otimes b \otimes c\rangle\langle a \otimes b \otimes c|$ for unit vectors
$a, b, c \in \mathbb{C}^2$. -/
def pureProductProjectors : Set (Matrix Qubit3 Qubit3 ℂ) :=
  {P | ∃ a b c : Fin 2 → ℂ,
    IsUnitVec2 a ∧ IsUnitVec2 b ∧ IsUnitVec2 c ∧ P = productProjector a b c}

/-- A three-qubit matrix is fully separable if it is a finite convex combination of
pure three-qubit product state projectors. -/
def IsFullySeparable (M : Matrix Qubit3 Qubit3 ℂ) : Prop :=
  M ∈ convexHull ℝ pureProductProjectors

/-- The white-noise mixture $(1 - \lambda)\rho + \lambda I_8 / 8$. -/
noncomputable def whiteNoiseMix (lam : ℝ) (ρ : Matrix Qubit3 Qubit3 ℂ) :
    Matrix Qubit3 Qubit3 ℂ :=
  ((1 - lam : ℝ) : ℂ) • ρ + ((lam / 8 : ℝ) : ℂ) • (1 : Matrix Qubit3 Qubit3 ℂ)

/-- The threshold parameter $\lambda_0 = 1 - 1/\sqrt{2}$. -/
noncomputable def lambda0 : ℝ := 1 - (Real.sqrt 2)⁻¹

/-- For every rank-four three-qubit PPT density matrix $\rho$, the white-noise mixture
$(1 - \lambda_0)\rho + \lambda_0 I_8 / 8$ at $\lambda_0 = 1 - 1/\sqrt{2}$ is fully
separable. -/
theorem main :
    ∀ ρ : Matrix Qubit3 Qubit3 ℂ,
      IsPPTDensityMatrix ρ → ρ.rank = 4 →
        IsFullySeparable (whiteNoiseMix lambda0 ρ) := by
  sorry

end OMA.S_rank_four_ppt_white_noise
