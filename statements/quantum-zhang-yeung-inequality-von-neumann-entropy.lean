import Mathlib

/-!
# Does the Zhang-Yeung inequality hold for the von Neumann entropy?

Source: https://arxiv.org/abs/2612.03820
Credit: @cgaray

Let `ρ` be a density matrix on `H_A ⊗ H_B ⊗ H_C ⊗ H_D` (finite-dimensional) and `S(X)` the von
Neumann entropy of the marginal of `ρ` on the subsystems `X`. With
`I(X:Y) = S(X) + S(Y) - S(XY)` and `I(X:Y|Z) = S(XZ) + S(YZ) - S(XYZ) - S(Z)`, the quantum
analogue of the Zhang-Yeung inequality is
  `2 I(C:D) ≤ I(A:B) + I(A:CD) + 3 I(C:D|A) + I(C:D|B)`.
Question: does it hold for every four-party quantum state of every finite dimension? This is
stated as the affirmative claim; a disproof is an explicit four-party state violating it.
Bao, Cao, Walter and Wang (arXiv 1507.05650) list it in this form as a candidate; Sun
(arXiv 2612.03820) and Fanizza (arXiv 2612.06097) state that the four-party case remains open.

Conventions:
* The parties `A, B, C, D` are `0, 1, 2, 3 : Fin 4`, with arbitrary finite dimensions `d k`
  (a dimension may be any natural number). `H_A ⊗ H_B ⊗ H_C ⊗ H_D` has the product basis
  indexed by `i : (k : Fin 4) → Fin (d k)`.
* A density matrix is positive semidefinite (hence Hermitian) with trace `1`.
* The marginal on `X ⊆ {A, B, C, D}` is the partial trace over the complement, indexed by
  `x : (k : X) → Fin (d k)`: its `(x, y)` entry sums `ρ i j` over the `i, j` that restrict to
  `x, y` on `X` and agree off `X`. The marginal on `∅` is the `1 × 1` matrix `(Tr ρ)`.
* `S(M) = -∑ λ log λ` over the eigenvalues of the Hermitian matrix `M` with multiplicity,
  natural logarithm (the inequality is linear and homogeneous, so the base does not matter).
  Marginals of a density matrix are Hermitian, so the junk value `0` for a non-Hermitian
  argument is never used.
-/

namespace OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy

open scoped ComplexOrder

/-- Basis labels of `H_A ⊗ H_B ⊗ H_C ⊗ H_D` with party dimensions `d`. -/
abbrev Idx (d : Fin 4 → ℕ) := (k : Fin 4) → Fin (d k)

/-- Basis labels of the subsystems in `X`. -/
abbrev SubIdx (d : Fin 4 → ℕ) (X : Finset (Fin 4)) := (k : X) → Fin (d k)

/-- The marginal of `ρ` on the subsystems `X`: the partial trace over the others. -/
noncomputable def marginal {d : Fin 4 → ℕ} (X : Finset (Fin 4))
    (ρ : Matrix (Idx d) (Idx d) ℂ) : Matrix (SubIdx d X) (SubIdx d X) ℂ := by
  classical
  exact fun x y => ∑ i : Idx d, ∑ j : Idx d,
    if (∀ k : X, i k = x k) ∧ (∀ k : X, j k = y k) ∧ (∀ k, k ∉ X → i k = j k) then ρ i j else 0

/-- Von Neumann entropy `-∑ λ log λ` over the eigenvalues, with multiplicity (natural log). -/
noncomputable def vnEntropy {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : ℝ := by
  classical
  exact if h : M.IsHermitian then ∑ i : ι, Real.negMulLog (h.eigenvalues i) else 0

/-- `S(X)`: the entropy of the marginal of `ρ` on `X`. -/
noncomputable def S {d : Fin 4 → ℕ} (ρ : Matrix (Idx d) (Idx d) ℂ) (X : Finset (Fin 4)) : ℝ :=
  vnEntropy (marginal X ρ)

/-- Mutual information `I(X:Y) = S(X) + S(Y) - S(XY)`. -/
noncomputable def mutualInfo {d : Fin 4 → ℕ} (ρ : Matrix (Idx d) (Idx d) ℂ)
    (X Y : Finset (Fin 4)) : ℝ :=
  S ρ X + S ρ Y - S ρ (X ∪ Y)

/-- Conditional mutual information `I(X:Y|Z) = S(XZ) + S(YZ) - S(XYZ) - S(Z)`. -/
noncomputable def condMutualInfo {d : Fin 4 → ℕ} (ρ : Matrix (Idx d) (Idx d) ℂ)
    (X Y Z : Finset (Fin 4)) : ℝ :=
  S ρ (X ∪ Z) + S ρ (Y ∪ Z) - S ρ (X ∪ Y ∪ Z) - S ρ Z

/-- The quantum Zhang-Yeung inequality, with `A, B, C, D = 0, 1, 2, 3`:
`2 I(C:D) ≤ I(A:B) + I(A:CD) + 3 I(C:D|A) + I(C:D|B)` for every four-party density matrix
of every finite dimension. -/
theorem main :
    ∀ (d : Fin 4 → ℕ) (ρ : Matrix (Idx d) (Idx d) ℂ), ρ.PosSemidef → ρ.trace = 1 →
      2 * mutualInfo ρ {2} {3} ≤
        mutualInfo ρ {0} {1} + mutualInfo ρ {0} {2, 3} + 3 * condMutualInfo ρ {2} {3} {0} +
          condMutualInfo ρ {2} {3} {1} := by
  sorry

end OMA.S_quantum_zhang_yeung_inequality_von_neumann_entropy
