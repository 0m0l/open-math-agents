import Mathlib

/-!
# Involution on the intersection of opposite Schubert cells in real full flag manifolds

Source: https://mathoverflow.net/questions/426398
Credit: @kent234535

Let `U_n` denote the group of unipotent upper-triangular matrices in `SL_n(ℝ)`. Under the
identification `u ↦ u · σ_+` with the maximal Schubert cell `C(σ_-)`, the intersection
`C(σ_+) ∩ C(σ_-)` of opposite maximal Schubert cells in the real full flag manifold is the
open subset of `U_n` where the `n - 1` upper-right block minor polynomials `p_k(u) = det u^(k)`
(`1 ≤ k < n`) are all nonzero. The involution `ι : u ↦ u⁻¹` preserves `C(σ_+) ∩ C(σ_-)`.

We formalize the affirmative answer to whether `ι` preserves at least one connected component
of `C(σ_+) ∩ C(σ_-)` for some `n ≥ 2` (specifically at `n = 8`).
-/

namespace OMA.S_mo_426398

/-- A real `n × n` matrix is unipotent upper-triangular if all diagonal entries are `1` and all
strictly lower-triangular entries are `0`. -/
def IsUnipotentUpper (n : ℕ) (u : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i : Fin n, u i i = 1) ∧ (∀ i j : Fin n, j < i → u i j = 0)

/-- The upper-right `k × k` block of an `n × n` matrix `u` (rows `0, …, k - 1` and columns
`n - k, …, n - 1`). -/
def upperRightBlock (n k : ℕ) (hk : k ≤ n) (u : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  u.submatrix (fun i : Fin k => ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
    (fun j : Fin k => ⟨n - k + j.1, by omega⟩)

/-- The minor polynomial `p_k(u) = det u^(k)`. -/
def minorPoly (n k : ℕ) (hk : k ≤ n) (u : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (upperRightBlock n k hk u).det

/-- The intersection `C(σ_+) ∩ C(σ_-)` of opposite maximal Schubert cells, viewed inside `U_n`
with the subspace topology inherited from `Matrix (Fin n) (Fin n) ℝ`. -/
def OpenCell (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {u | IsUnipotentUpper n u ∧
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k → minorPoly n k (Nat.le_of_lt hk) u ≠ 0}

/-- There exists `n ≥ 2` and a connected component `C` of `C(σ_+) ∩ C(σ_-)` preserved by the
matrix-inverse involution `ι(u) = u⁻¹`. -/
theorem main :
    ∃ n : ℕ, 2 ≤ n ∧
      ∃ C : Set (OpenCell n),
        (∃ u : OpenCell n, C = connectedComponent u) ∧
        (∀ x : OpenCell n, ∃ hx : x.1⁻¹ ∈ OpenCell n,
          (x ∈ C ↔ (⟨x.1⁻¹, hx⟩ : OpenCell n) ∈ C)) := by
  sorry

end OMA.S_mo_426398
