import Mathlib

/-!
# Distance spectra of uniform tilings (the proposed distance-two formula for 3.3.3.4.4)

Source: https://mathoverflow.net/questions/369652 (Hans-Peter Stricker, 20 August 2020)
Credit: @sobrien032

> In general – i.e. for arbitrary configurations $(n_1.n_2.\cdots.n_k)^m$ with $k>1$ – it should hold that
>
> $$\delta(2) = m \big(m  k^2 - 3 k + \sum_{i=1}^k \min(n_i - 3, 2)\big)$$

Scope: narrower than the question. `main` states the proposed k > 1 formula for δ(2) only for the Euclidean elongated triangular tiling (3.3.3.4.4). The disproof refutes the universal formula through this instance. An adjusted formula, hyperbolic and other tilings, and spectra at distances d ≥ 3 are outside scope.

`main` states that the number of vertices at graph distance two from every vertex of this
tiling equals the proposed expression at k = 5 and m = 1.

## Conventions and geometric realization
* The vertices are indexed by `(i,j) : ℤ × ℤ`, including all negative rows and columns.
  Write `j = 2t + r` with `r ∈ {0,1}` and put `h = √3/2`. Place `(i,j)` at
  `(i + t/2, t(1+h) + r)` in the Euclidean plane. Consecutive rows are separated by 1
  or h, and the row heights tend to both infinities. The alternating strips cover the plane.
* An even-to-odd strip has aligned rows. For each integer i take the unit square whose
  lower and upper sides join indices i and i+1 on the two rows. An odd-to-even strip
  has lower vertices `L_i` and upper vertices `U_i` with the upper row shifted right by 1/2.
  Its unit equilateral triangles are `L_i L_(i+1) U_i` and `U_(i-1) U_i L_i` for all i.
  At fractional height s in this strip and with the lower-row shift suppressed, their
  horizontal intervals are `[i+s/2,i+1-s/2]` and `[i-s/2,i+s/2]`. These intervals
  partition the line with disjoint interiors for `0 < s < 1`. The strips meet on complete
  row edges, so the tiling is edge-to-edge. The face edges give exactly `tilingGraph`.
  Between consecutive rows they join equal indices and, in triangle strips, the lower
  index i to the upper index i−1. Within rows they join consecutive indices.
* Translations by `(1,0)` and `(1/2,1+h)` preserve the face pattern and act transitively
  within each row parity. Reflection in `y = 1/2` interchanges the parities, taking `(i,j)`
  to `(i+t,1-j)` in row indices and preserving the square and triangle strips and their
  face edges. This makes the Archimedean Euclidean tiling vertex-transitive. At each vertex the triangle strip
  contributes three consecutive triangles and the square strip two consecutive squares.
  Up to cyclic order and reversal, the vertex word is therefore `(3.3.3.4.4)`. Its length
  is five and it is nonconstant, so the least repeating block has k = 5 and m = 1.
* `neighbors` lists the five incident graph neighbors in row coordinates. `secondShell`
  filters the finite union of their neighborhoods by Mathlib's `SimpleGraph.edist`.
  Every vertex at distance two admits a two-edge walk and is included in these candidates.
  This counts distinct vertices in the infinite tiling by shortest edge-path length.
* `proposedDistanceTwo` uses integer arithmetic for the asker's exact expression. `Fin k`
  indexes the k entries of the base word. For `(3.3.3.4.4)` the expression gives 12.
  For the post's different example `(3.4)^3`, k = 2 and m = 3, it gives the reported 21.
  The requests for available formulas, a systematic derivation, and possible generating
  functions are outside this test of the proposed equality.
-/

namespace OMA.S_mo_369652

/-- A face edge from a lower row to the next row up. -/
def upwardEdge (u v : ℤ × ℤ) : Prop :=
  v.2 = u.2 + 1 ∧ (v.1 = u.1 ∨ (u.2 % 2 = 1 ∧ v.1 = u.1 - 1))

/-- The graph of the edges of the elongated triangular tiling. -/
def tilingGraph : SimpleGraph (ℤ × ℤ) where
  Adj u v := (v.2 = u.2 ∧ (v.1 = u.1 + 1 ∨ v.1 = u.1 - 1)) ∨
    upwardEdge u v ∨ upwardEdge v u
  symm.symm u v huv := by
    rcases huv with ⟨hrow, hcol | hcol⟩ | h | h
    · exact Or.inl ⟨hrow.symm, Or.inr (by omega)⟩
    · exact Or.inl ⟨hrow.symm, Or.inl (by omega)⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  loopless.irrefl u huu := by
    simp only [upwardEdge] at huu
    omega

/-- The two horizontal, two aligned inter-row, and one diagonal neighbors. -/
def neighbors (u : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  insert (if u.2 % 2 = 1 then (u.1 - 1, u.2 + 1) else (u.1 + 1, u.2 - 1))
    {(u.1 - 1, u.2), (u.1 + 1, u.2), (u.1, u.2 - 1), (u.1, u.2 + 1)}

open Classical in
/-- The exact-distance-two shell within the finite set of two-edge endpoints. -/
noncomputable def secondShell (root : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  ((neighbors root).biUnion neighbors).filter fun v => tilingGraph.edist root v = 2

/-- The least repeating face-size word of the elongated triangular tiling. -/
def faceSizes : Fin 5 → ℤ := ![3, 3, 3, 4, 4]

/-- The formula proposed in the question for a word of length k repeated m times. -/
def proposedDistanceTwo (k m : ℕ) (word : Fin k → ℤ) : ℤ :=
  (m : ℤ) * ((m : ℤ) * (k : ℤ)^2 - 3 * (k : ℤ) + ∑ i : Fin k, min (word i - 3) 2)

theorem main : ∀ root : ℤ × ℤ,
    ((secondShell root).card : ℤ) = proposedDistanceTwo 5 1 faceSizes := by
  sorry

end OMA.S_mo_369652
