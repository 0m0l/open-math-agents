import Mathlib

open Filter
open scoped Topology

namespace OMA.S_forest_quiver_topological_zero_pole

noncomputable section

open scoped Classical

/-- Each linear extension assigns the vertices their positions in a total order. -/
def linearExtensions (P : Type*) [PartialOrder P] [Fintype P] :
    Finset (P ≃ Fin (Fintype.card P)) :=
  Finset.univ.filter fun σ => StrictMono σ

variable {P : Type*} [PartialOrder P] [Fintype P] {n : ℕ}

/-- We orient each Hasse edge from the lower vertex to the upper vertex. -/
def lowerCovers (y : P) : Finset P :=
  Finset.univ.filter fun x => x ⋖ y

/-- The order ideal up to and including step `a` has `heights σ a x` boxes over `x`. -/
def heights (σ : P × Fin n ≃ Fin (Fintype.card (P × Fin n)))
    (a : P × Fin n) (x : P) : ℕ :=
  (Finset.univ.filter fun j : Fin n => σ (x, j) ≤ σ a).card

/-- The increment at `y` has unconditioned factor `n - h y + 1`. Each incoming
edge replaces one copy of this factor by `h x - h y + 1`. Heights are taken
immediately after the increment. -/
def stepWeight (n : ℕ) (h : P → ℕ) (y : P) : ℂ :=
  let b := (n : ℂ) - h y + 1
  b * ∏ x ∈ lowerCovers y, (((h x : ℂ) - h y + 1) / b)

/-- Linear factor for a nonempty ideal, with one correction for each cover. -/
def stepDenominator (n : ℕ) (h : P → ℕ) (s : ℂ) : ℂ :=
  (∑ x : P, (h x : ℂ) * (s - ((n : ℂ) - h x))) +
    ∑ y : P, ∑ x ∈ lowerCovers y, ((n : ℂ) - h x) * h y

/-- Maximal-chain formula for the topological representation zeta function of
the forest quiver with rank n and identity arrows. Linear extensions of the
product poset index maximal chains of order ideals. Each box indexes the
nonempty ideal obtained when that box is added. -/
def topologicalZeta (P : Type*) [PartialOrder P] [Fintype P] (n : ℕ) (s : ℂ) : ℂ :=
  ∑ σ ∈ linearExtensions (P × Fin n), ∏ a : P × Fin n,
    stepWeight n (heights σ a) a.1 / stepDenominator n (heights σ a) s

/-- Topological submodule zeta function of the free module of rank n. -/
def moduleZeta (n : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, (s - (j : ℂ))⁻¹

/-- For order zero we require regularity and a nonzero value at the origin. -/
def hasPoleOrderAtZero (f : ℂ → ℂ) (m : ℕ) : Prop :=
  if m = 0 then AnalyticAt ℂ f 0 ∧ f 0 ≠ 0
  else MeromorphicAt f 0 ∧ meromorphicOrderAt f 0 = ↑(-(m : ℤ))

/-
The maximal-chain expression above is reconstructed from the forest
lattice-counting formula. The linked preprint was unavailable for direct
comparison.

To see which factors vanish at zero, put v(x) = h(x)(n - h(x)).
For x ⋖ y the edge term h(y)(n - h(x)) is at most both v(x) and v(y).
Root each tree arbitrarily and charge each edge to its child. The negative
of the denominator at zero is at least the sum of the root terms. Since
any vertex can be a root, vanishing requires all heights to be 0 or n.
Conversely these heights give vanishing because h is antitone.

Thus at most m factors vanish, with equality precisely when the boxes over
each vertex occur in one block. The block orders are the linear extensions
of P. In block i (starting at 1), the weights multiply to n!, the first
n - 1 denominators at zero are -k(n - k), and the last denominator is i*n*s.
After division by one moduleZeta the block therefore contributes 1/i in
the limit. All other chains contribute zero after normalization. The empty
poset has a single empty chain of weight one.
-/
theorem main :
    ∀ (P : Type*) [PartialOrder P] [Fintype P], (SimpleGraph.hasse P).IsAcyclic →
      ∀ n : ℕ, 1 ≤ n →
        let m := Fintype.card P
        let Z := topologicalZeta P n
        hasPoleOrderAtZero Z m ∧
          Tendsto (fun s : ℂ => Z s / moduleZeta n s ^ m) (𝓝[≠] 0)
            (𝓝 (((linearExtensions P).card : ℂ) / (m.factorial : ℂ))) := by
  sorry

end

end OMA.S_forest_quiver_topological_zero_pole
