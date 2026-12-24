import Mathlib

/-!
# Corner boxes and a Boolean interval of Young's lattice (Buttitta–Stelzer, Lemma 3.6)

Source: https://arxiv.org/abs/2608.14910 (Liam Buttitta, Ada Stelzer, Towards combinatorial
derivations of K-polynomials for determinantal varieties, Section 3 (Technical lemmas),
Lemma 3.6)

> Lemma. Let ν₊ = ν₊(λ, μ) and let ν₋¹ = ν₋¹(λ, μ). If ν₋¹ ⊆ ν₊, then each box 𝖻 ∈ ν₊/ν₋¹ is
> a corner box of ν₊. Thus the interval [ν₋¹, ν₊] is a subset lattice on the boxes of ν₊/ν₋¹.

with the paper's definitions: ν₊(λ, μ) = λ ∩ μ and ν₋ᵏ(λ, μ) = ctrimₖ(λ) ∪ rtrimₖ(μ)
(Definition 3.1), where the column trimming ctrimₖ(λ) removes the bottommost k boxes from each
column of λ and the row trimming rtrimₖ(μ) removes the rightmost k boxes from each row of μ
(Definition 2.24); a corner box (Definition 2.2) is a box with neither a box below it nor a
box to its right.

What is stated: the lemma (the case k = 1 of these definitions, as in the paper), both parts:
under ν₋¹ ⊆ ν₊, every box of ν₊ ∖ ν₋¹ is a corner box of ν₊, and the interval [ν₋¹, ν₊] of
Young's lattice (Young diagrams ordered by containment) is order-isomorphic to the lattice of
subsets of the set of boxes ν₊ ∖ ν₋¹ ordered by inclusion.

Conventions: partitions are Mathlib's `YoungDiagram`s (English notation, cell `(i, j)` in row i
and column j, indexed from 0 instead of 1, which changes nothing here); the box below `(i, j)` is
`(i + 1, j)` and the box to its right is `(i, j + 1)`. Thus ctrim₁(λ) is the set of cells
`(i, j)` with `(i + 1, j) ∈ λ` and rtrim₁(μ) is the set of cells `(i, j)` with `(i, j + 1) ∈ μ`.
Union and intersection of diagrams are `⊔` and `⊓`, containment is `≤`, the interval is
`Set.Icc`, and the subset lattice is the subtype of finsets of cells contained in ν₊ ∖ ν₋¹.
-/

namespace OMA.S_arxiv_2608_14910

/-- Column trimming `ctrim₁(la)`: remove the bottom box of each column, i.e. keep the cells
`(i, j)` such that `(i + 1, j) ∈ la`. -/
def ctrim1 (la : YoungDiagram) : YoungDiagram where
  cells := la.cells.filter (fun c => (c.1 + 1, c.2) ∈ la.cells)
  isLowerSet := by
    intro a b hba ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    obtain ⟨h1, h2⟩ := ha
    refine ⟨la.isLowerSet hba h1, la.isLowerSet ?_ h2⟩
    exact Prod.mk_le_mk.mpr ⟨by have := hba.1; omega, hba.2⟩

/-- Row trimming `rtrim₁(mu)`: remove the rightmost box of each row, i.e. keep the cells
`(i, j)` such that `(i, j + 1) ∈ mu`. -/
def rtrim1 (mu : YoungDiagram) : YoungDiagram where
  cells := mu.cells.filter (fun c => (c.1, c.2 + 1) ∈ mu.cells)
  isLowerSet := by
    intro a b hba ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
    obtain ⟨h1, h2⟩ := ha
    refine ⟨mu.isLowerSet hba h1, mu.isLowerSet ?_ h2⟩
    exact Prod.mk_le_mk.mpr ⟨hba.1, by have := hba.2; omega⟩

/-- `ν₋¹(la, mu) = ctrim₁(la) ∪ rtrim₁(mu)`. -/
def nuMinus (la mu : YoungDiagram) : YoungDiagram := ctrim1 la ⊔ rtrim1 mu

/-- `ν₊(la, mu) = la ∩ mu`. -/
def nuPlus (la mu : YoungDiagram) : YoungDiagram := la ⊓ mu

theorem main : ∀ la mu : YoungDiagram, nuMinus la mu ≤ nuPlus la mu →
    (∀ b ∈ (nuPlus la mu).cells \ (nuMinus la mu).cells,
      (b.1 + 1, b.2) ∉ nuPlus la mu ∧ (b.1, b.2 + 1) ∉ nuPlus la mu) ∧
    Nonempty (Set.Icc (nuMinus la mu) (nuPlus la mu) ≃o
      {S : Finset (ℕ × ℕ) // S ⊆ (nuPlus la mu).cells \ (nuMinus la mu).cells}) := by
  sorry

end OMA.S_arxiv_2608_14910
