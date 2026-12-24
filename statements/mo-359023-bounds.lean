import Mathlib

/-!
MathOverflow 359023-bounds
Source: https://mathoverflow.net/questions/359023
Credit: @asieke

For a complex `n × n` matrix `A` put `M(A) = max_{U unitary} ∑_{i,j} |(U A)_{ij}|`.
The source asks for upper and lower bounds on `M(A)` valid in every dimension `n ≥ 1`
(for instance in terms of the column norms or the singular values of `A`), and for necessary
optimality conditions for the maximizing unitaries.  The theorem gives an explicit answer:

* the maximum exists;
* with `S = ∑_j ‖A e_j‖₂`,
  `(√π / 2) √n S ≤ n Γ(n) Γ(3/2) / Γ(n + 1/2) S ≤ M(A) ≤ √n S`;
* `√π / 2` and `1` are the best dimension-free constants in `c √n S ≤ M(A) ≤ C √n S`,
  even when only invertible matrices are allowed, and the upper bound is attained by an
  invertible matrix in each dimension;
* the corresponding bounds in terms of the singular values;
* if `U` is a maximizer and `B = U A`, then every nonzero column of `A` gives a column of `B`
  without zero entries, and `B (sign B)ᴴ` is Hermitian positive semidefinite, with trace `M(A)`.
-/

namespace OMA.S_mo_359023_bounds

open Matrix
open scoped ComplexOrder

/-- The entrywise `ℓ¹` norm `∑_{i,j} |B i j|`. -/
noncomputable def entryNorm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i, ∑ j, ‖B i j‖

/-- `M(A)`, the supremum of `‖U A‖₁` over unitary `U` (shown below to be a maximum). -/
noncomputable def M {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sSup {x : ℝ | ∃ U ∈ unitaryGroup (Fin n) ℂ, x = entryNorm (U * A)}

/-- The Euclidean norm of the `j`-th column of `A`. -/
noncomputable def colNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ :=
  √(∑ i, ‖A i j‖ ^ 2)

/-- The singular values of `A`: square roots of the eigenvalues of `Aᴴ A`. -/
noncomputable def singularValue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  √((isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The matrix of phases `B i j / |B i j|`, with value `0` where `B i j = 0`. -/
noncomputable def signMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if B i j = 0 then 0 else B i j / (‖B i j‖ : ℂ)

theorem main :
    -- the maximum defining `M(A)` exists
    (∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ,
      IsGreatest {x : ℝ | ∃ U ∈ unitaryGroup (Fin n) ℂ, x = entryNorm (U * A)} (M A)) ∧
    -- two-sided bounds in terms of the column norms
    (∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ,
      √Real.pi / 2 * √(n : ℝ) * ∑ j, colNorm A j ≤
        n * Real.Gamma n * Real.Gamma (3 / 2) / Real.Gamma (n + 1 / 2) * ∑ j, colNorm A j ∧
      n * Real.Gamma n * Real.Gamma (3 / 2) / Real.Gamma (n + 1 / 2) * ∑ j, colNorm A j ≤ M A ∧
      M A ≤ √(n : ℝ) * ∑ j, colNorm A j) ∧
    -- `√π / 2` is the best constant in the lower bound, already for invertible matrices
    IsGreatest {c : ℝ | ∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A →
      c * √(n : ℝ) * ∑ j, colNorm A j ≤ M A} (√Real.pi / 2) ∧
    -- the upper bound is attained by an invertible matrix in every dimension
    (∀ n : ℕ, 1 ≤ n → ∃ A : Matrix (Fin n) (Fin n) ℂ, IsUnit A ∧
      M A = √(n : ℝ) * ∑ j, colNorm A j) ∧
    -- two-sided bounds in terms of the singular values
    (∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ,
      √Real.pi / 2 * √(n : ℝ) * √(∑ i, singularValue A i ^ 2) ≤ M A ∧
      M A ≤ n * √(∑ i, singularValue A i ^ 2)) ∧
    -- necessary conditions satisfied by every unitary maximizer
    (∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℂ, ∀ U ∈ unitaryGroup (Fin n) ℂ,
      entryNorm (U * A) = M A →
      (∀ j, (∃ k, A k j ≠ 0) → ∀ i, (U * A) i j ≠ 0) ∧
      (U * A * (signMatrix (U * A))ᴴ).PosSemidef ∧
      (U * A * (signMatrix (U * A))ᴴ).trace = (M A : ℂ)) := by
  sorry

end OMA.S_mo_359023_bounds
