import Mathlib

namespace OMA.S_mo_207976

open Set Topology CWComplex

variable {X : Type*} [TopologicalSpace X] {C : Set X}

/-- A CW structure is regular when each characteristic map embeds its closed ball.
On the Hausdorff spaces in the question, injectivity suffices because the map is
continuous on a compact closed ball. -/
def IsRegular [CWComplex C] : Prop :=
  ∀ (m : ℕ) (c : cell C m), InjOn (map m c) (Metric.closedBall 0 1)

/-- The union of the open cell itself and the interiors of the cells whose
boundary contains its closure. -/
def openStar [CWComplex C] (d : ℕ) (σ : cell C d) : Set X :=
  openCell d σ ∪
    ⋃ (m : ℕ) (τ : cell C m) (_ : closedCell d σ ⊆ cellFrontier m τ),
      openCell m τ

/--
Contractibility of a regular CW sphere minus the open star of a cell.

Source https://mathoverflow.net/questions/207976, asked by Vidit Nanda.
Credit @evnsnclr.

The first sentence asks about any regular CW decomposition of a space homeomorphic
to the n-sphere and a cell of dimension d in the inclusive range from 0 to n.
The ambient space carries the CW structure on its entire underlying set. The
n-sphere is the unit sphere in real Euclidean space of dimension n + 1, including
the two-point sphere at n = 0. Regularity is expressed by `IsRegular`.

The parenthetical definition in the question removes the interior of the chosen
cell and the interiors of the cells whose boundary contains its closure.
Mathlib's `openCell` gives each cell interior, `closedCell` gives its closure,
and `cellFrontier` gives its boundary.
The claim that the remaining complex is contractible uses the inherited subspace
topology and Mathlib's homotopy equivalence to a point. Finiteness follows from
compactness, as noted in the edit and Mingcong Zeng's comment.

For the two-point sphere, the bigon circle and the boundaries of a tetrahedron
and a cube, a finite enumeration checked all 46 choices of cell. The removed
cell counts by dimension matched direct incidence counts, and the order complex
of the remaining cells collapsed to a single vertex in every case.

Not stated here: the conditional follow-up about what additional hypotheses might
suffice, since the theorem states the central claim without extra hypotheses.
-/
theorem main :
    ∀ {X : Type*} [TopologicalSpace X] (n : ℕ) [CWComplex (univ : Set X)],
    Nonempty (X ≃ₜ ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) →
    IsRegular (C := (univ : Set X)) →
    ∀ (d : ℕ), d ≤ n → ∀ (σ : cell (univ : Set X) d),
    ContractibleSpace ↥((openStar d σ)ᶜ) := by
  sorry

end OMA.S_mo_207976

