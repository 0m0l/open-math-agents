import Mathlib

/-!
# Link in RP^3 and the Topological Vertex: Young Diagram Framing, Plane Partitions, and Symmetry

Source: https://arxiv.org/abs/2501.12566
(John Chae, "Link in RP^3 and the Topological Vertex": the topological vertex framing exponent
`κ(μ)` in the Introduction, Appendix A.1 (2d partitions, transpose, skew partitions, and the
example `{5, 4, 3, 2, 2, 1} / {3, 2}`), Appendix A.2 (3d plane partitions and layer counting), and
Appendix B (`q ↔ t` symmetry of the low-order coefficients of `Z_{∅∅}(Q_b, Q_f, t, q)`).)

Conventions mapped to Mathlib:
- 2d partitions are Mathlib's `YoungDiagram` (0-indexed cells `(i, j) : ℕ × ℕ`).
- The framing exponent is `kappa μ = ∑ c ∈ μ.cells, (2 * (c.2 : ℤ) - 2 * (c.1 : ℤ))`, proved
  equal to `‖μ‖² - ‖μ^t‖²` where `‖μ‖² = ∑ i, (rowLen μ i)²` and `‖μ^t‖² = ∑ j, (colLen μ j)²`.
- Finite 3d plane partitions on a rectangle `Fin M × Fin N` are functions `π : Fin M → Fin N → ℕ`
  antitone in both coordinates.

Not stated:
- Geometric transition on `T*RP³`, refined topological vertex gluing, skew Schur functions,
  positive integer `q`-expansion conjectures (Conjectures 1–3), and the `O(Q^4)` remainder of
  `Z_{∅∅}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2501_12566

def kappa (μ : YoungDiagram) : ℤ :=
  ∑ c ∈ μ.cells, (2 * (c.2 : ℤ) - 2 * (c.1 : ℤ))

def rowSqNorm (μ : YoungDiagram) : ℤ :=
  ∑ i ∈ Finset.range (μ.colLen 0), ((μ.rowLen i : ℤ) ^ 2)

def colSqNorm (μ : YoungDiagram) : ℤ :=
  ∑ j ∈ Finset.range (μ.rowLen 0), ((μ.colLen j : ℤ) ^ 2)

def skewCells (ν lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  ν.cells \ lam.cells

def IsPlanePartition {M N : ℕ} (π : Fin M → Fin N → ℕ) : Prop :=
  ∀ i₁ i₂ : Fin M, ∀ j₁ j₂ : Fin N, i₁ ≤ i₂ → j₁ ≤ j₂ → π i₂ j₂ ≤ π i₁ j₁

def z00Q1 (Qb Qf t q : ℚ) : ℚ :=
  2 * Qb + Qf * (t + q)

def z00Q2b (t q : ℚ) : ℚ :=
  3 + q + t + 3 * q * t

def z00Q2bf (t q : ℚ) : ℚ :=
  t ^ 2 - t ^ 4 + 2 * q * t * (1 + t) + 2 * q ^ 3 * t ^ 2 * (1 + t) +
    q ^ 4 * (-1 + t ^ 2) + q ^ 2 * (1 + t) ^ 2 * (1 + t ^ 2)

def z00Q2f (t q : ℚ) : ℚ :=
  q ^ 3 * t + t ^ 2 + q ^ 2 * (1 + t + t ^ 2) + q * t * (1 + t + t ^ 2)

def MainClaim : Prop :=
  (∀ μ : YoungDiagram,
    μ.transpose.transpose = μ ∧
    μ.transpose.cells.card = μ.cells.card ∧
    kappa μ = rowSqNorm μ - colSqNorm μ ∧
    kappa μ.transpose = -kappa μ ∧
    (μ.transpose = μ → kappa μ = 0)) ∧
  (∀ ν lam : YoungDiagram,
    lam ≤ ν →
    (skewCells ν lam).card = ν.cells.card - lam.cells.card ∧
    (skewCells ν lam).image Prod.swap = skewCells ν.transpose lam.transpose) ∧
  (∃ (ν lam : YoungDiagram),
    ν.rowLens = [6, 5, 3, 2, 1] ∧
    lam.rowLens = [2, 2, 1] ∧
    lam ≤ ν ∧
    ν.cells.card = 17 ∧
    lam.cells.card = 5 ∧
    (skewCells ν lam).card = 12) ∧
  (∀ (M N H : ℕ) (π : Fin M → Fin N → ℕ),
    IsPlanePartition π →
    (∀ i j, π i j ≤ H) →
    (∑ i : Fin M, ∑ j : Fin N, π i j) =
      ∑ k ∈ Finset.range H,
        ((Finset.univ : Finset (Fin M × Fin N)).filter (fun p => k < π p.1 p.2)).card) ∧
  (∀ (Qb Qf t q : ℚ),
    z00Q1 Qb Qf t q = z00Q1 Qb Qf q t ∧
    z00Q2b t q = z00Q2b q t ∧
    (z00Q2bf t q = z00Q2bf q t) ∧
    (z00Q2f t q = z00Q2f q t))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2501_12566
