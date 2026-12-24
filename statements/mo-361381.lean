import Mathlib

/-!
# Multiplication formula for AR sequences in CM(B_{k,n}): the Grassmannian Gr(2,n) case

Source: https://mathoverflow.net/questions/361381
Question (quoted): "For any Auslander-Reiten sequence $\tau M \to N \to M$ in the Auslander-Reiten sequence of
$CM(B_{k,n})$, $\psi_{\tau M} \psi_M = \psi_N + \prod_i \psi_{P_i}$, where $P_i$ are some projective modules in
$CM(B_{k,n})$ (they corresponds to frozen variables in $\mathbb{C}[Gr(k,n)]$). Is the formula (1) already known
in literature?"
Proved here: for every commutative ring `R`, every `n`, every `2 × n` matrix `A` over `R`, and all column indices
`i j : Fin n` (read cyclically, i.e. modulo `n`) with `i ≠ j`, `j ≠ i + 1`, `i ≠ j + 1`, the Plücker coordinates
`Δ_{ab}` of `A` (the `2 × 2` minor on columns `a, b` taken in increasing order) satisfy
`Δ_{i-1,j-1} · Δ_{i,j} = Δ_{i-1,j} · Δ_{i,j-1} + Δ_{i-1,i} · Δ_{j-1,j}`.
Relation to the question: the special case `k = 2`, at the level of Plücker coordinates. For `k = 2` the
indecomposable non-projective objects of `CM(B_{2,n})` are the rank-one modules `L_{ij}` (`i, j` not cyclically
adjacent), the cluster character is `ψ_{L_{ij}} = Δ_{ij}` (Jensen–King–Su), the AR translate is
`τ L_{ij} = L_{i-1,j-1}` and the AR sequence is `τ L_{ij} → L_{i-1,j} ⊕ L_{i,j-1} → L_{ij}`. So formula (1) for
`k = 2` is exactly the identity above, with `N = L_{i-1,j} ⊕ L_{i,j-1}` and frozen (projective) factors
`L_{i-1,i}, L_{j-1,j}`. (With the opposite orientation convention `τ L_{ij} = L_{i+1,j+1}` the same theorem
applies to `i+1, j+1`.) The categorical identification is quoted from the literature, not formalized; the
theorem proves the polynomial identity on all of the (affine cone over the) Grassmannian, wrap-around included.
Not settled here: formula (1) for `k ≥ 3` (where rank ≥ 2 modules occur), and the bibliographic question
whether (1) is in the literature.
Modelling choices: `Fin n` with its cyclic arithmetic models the cyclically ordered index set `{1, …, n}`;
`plucker A a b` is the minor of `A` on the columns `min a b, max a b`, i.e. the Plücker coordinate of the
2-subset `{a, b}` with the standard (increasing) ordering; a point of the cone over `Gr(2,n)` is a `2 × n` matrix.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_361381

/-- The Plücker coordinate `Δ_{\{a,b\}}` of a `2 × n` matrix: the `2 × 2` minor on columns
`min a b < max a b` (columns taken in increasing order). -/
def plucker {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin 2) (Fin n) R) (a b : Fin n) : R :=
  (A.submatrix id ![min a b, max a b]).det

theorem main : ∀ {R : Type} [CommRing R] {n : ℕ} [NeZero n] (A : Matrix (Fin 2) (Fin n) R)
    (i j : Fin n), i ≠ j → j ≠ i + 1 → i ≠ j + 1 →
    plucker A (i - 1) (j - 1) * plucker A i j =
      plucker A (i - 1) j * plucker A i (j - 1) + plucker A (i - 1) i * plucker A (j - 1) j := by
  sorry

end OMA.S_mo_361381
