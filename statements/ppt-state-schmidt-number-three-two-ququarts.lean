import Mathlib

/-!
# Is there a PPT state of two ququarts with Schmidt number three?

Source: https://arxiv.org/abs/2402.12966
Problem: https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts
Credit: @sirrenderstudios

Let H = C^4 tensor C^4. A density matrix on H is a positive semidefinite 16x16 complex matrix rho
with trace 1. Its partial transpose is rho^Gamma = (id tensor T)(rho), i.e.
<ij| rho^Gamma |kl> = <il| rho |kj>, and rho is PPT if rho^Gamma is positive semidefinite.
The Schmidt rank of a nonzero vector psi = sum_{i,j} c_{ij} e_i tensor e_j in H is the rank of the
4x4 matrix (c_{ij}). The Schmidt number of rho is the least k such that rho is a finite convex
combination sum_m p_m |psi_m><psi_m| of projectors onto unit vectors psi_m of Schmidt rank at most k.

Question: does there exist a PPT density matrix on C^4 tensor C^4 with Schmidt number at least 3,
that is, one that is not a finite convex combination of projectors onto unit vectors of Schmidt
rank at most 2?
-/

namespace OMA.S_ppt_state_schmidt_number_three_two_ququarts

open scoped ComplexOrder

/-- Computational basis index of C^4 tensor C^4. -/
abbrev Idx : Type := Fin 4 × Fin 4

/-- A density matrix on C^4 tensor C^4: positive semidefinite with trace 1. -/
def IsDensityMatrix (ρ : Matrix Idx Idx ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose (id tensor T)(rho): <ij| rho^Gamma |kl> = <il| rho |kj>. -/
def partialTranspose (ρ : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  Matrix.of fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- rho is PPT if its partial transpose is positive semidefinite. -/
def IsPPT (ρ : Matrix Idx Idx ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A unit vector: sum of squared moduli of its coordinates is 1. -/
def IsUnitVec (ψ : Idx → ℂ) : Prop :=
  ∑ p : Idx, ‖ψ p‖ ^ 2 = 1

/-- The rank-one projector |psi><psi|. -/
def projector (ψ : Idx → ℂ) : Matrix Idx Idx ℂ :=
  Matrix.of fun p q => ψ p * star (ψ q)

/-- The 4x4 coefficient matrix (c_{ij}) of psi. -/
def coeffMatrix (ψ : Idx → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ψ (i, j)

/-- The Schmidt rank of psi: the rank of its 4x4 coefficient matrix. -/
noncomputable def schmidtRank (ψ : Idx → ℂ) : ℕ :=
  (coeffMatrix ψ).rank

/-- rho has Schmidt number at most k if it is a finite convex combination of projectors onto
unit vectors of Schmidt rank at most k. -/
def HasSchmidtNumberLe (ρ : Matrix Idx Idx ℂ) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (ψ : Fin n → Idx → ℂ),
    (∀ m, 0 ≤ p m) ∧
    (∑ m, p m = 1) ∧
    (∀ m, IsUnitVec (ψ m)) ∧
    (∀ m, schmidtRank (ψ m) ≤ k) ∧
    ρ = ∑ m, ((p m : ℂ) • projector (ψ m))

/-- Does there exist a PPT density matrix on C^4 tensor C^4 with Schmidt number at least 3,
i.e. one that is not a finite convex combination of projectors onto unit vectors of Schmidt
rank at most 2? -/
theorem main :
    ∃ ρ : Matrix Idx Idx ℂ,
      IsDensityMatrix ρ ∧ IsPPT ρ ∧ ¬ HasSchmidtNumberLe ρ 2 := by
  sorry

end OMA.S_ppt_state_schmidt_number_three_two_ququarts
