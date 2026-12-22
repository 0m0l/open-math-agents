import Mathlib

/-!
Source: https://mathoverflow.net/questions/355093

Fix a smooth projective complex curve `Y₀` of genus two. For a connected étale
double cover `Y₁ → Y₀` with deck involution `σ`, set `f(P) = [σ(P) - P]`
in the Jacobian `J₁` of `Y₁`. The minimum, over such covers and connected
components of the pullback of `[2] : J₁ → J₁` by `f`, of the degree of
the component over `Y₁` is four.

We use the cellular monodromy formulation of this degree. Analytification and
Riemann existence identify the connected étale double covers of each fixed
`Y₀` with the nonzero characters to `ℤ/2` on its four surface generators
`a, b, c, d`. Each character is possible because the relation is
`[a,b][c,d]`. Its four values, in that order from low to high bit, give
the mask `twist`. The zero mask describes the disconnected cover.

The Abel–Jacobi map identifies the integral first homology of `Y₁` with the
period lattice of `J₁`. Under this identification `f` induces `σ_* - 1`;
changing the base point of the Abel–Jacobi map contributes only a translation.
The monodromy of the pulled-back doubling cover is therefore the image of
`σ_* - 1` on first homology with coefficients in `ℤ/2`. All its orbits in the
fiber are cosets of this image and have its cardinality. Each orbit represents
one connected component, and its cardinality is the component's degree.

In the lifted surface cell structure a mod-two one-chain is a pair of
four-bit masks `(u,v)`, one for each sheet. Its boundary vanishes exactly when
`twist` has even overlap with `u ⊕ v`: each edge with nonzero character joins
the two vertices, and the others are loops. Applying deck-minus-identity sends
this cycle to `(w,w)` with `w = u ⊕ v`. Every such `w` is obtained from the
cycle `(w,0)`. Each lift of the two-cell has the same mod-two boundary
`(r,r)`: the forward and backward copies of an edge of a commutator lie on
different sheets exactly when its partner generator has nonzero character.
Thus `r` swaps the bits of `a,b` and the bits of `c,d` in `twist`. The
diagonal cycles are counted modulo this boundary by taking the smaller mask
in each pair `w, w ⊕ r`.
-/

namespace OMA.S_mo_355093

/-- True when the intersection of the two masks has even cardinality. -/
def evenOverlap (twist w : BitVec 4) : Bool :=
  let z := twist &&& w
  (z.getLsbD 0 != z.getLsbD 1) == (z.getLsbD 2 != z.getLsbD 3)

/-- The mask of the lifted two-cell boundary on either sheet. -/
def faceBoundary (twist : BitVec 4) : BitVec 4 :=
  ((twist &&& 5) <<< 1) ||| ((twist &&& 10) >>> 1)

/-- The degree of any component for the cover specified by the character. -/
def componentDegree (t : Fin 16) : ℕ :=
  let twist := BitVec.ofNat 4 t.val
  ((Finset.univ.filter fun w : Fin 16 =>
      evenOverlap twist (BitVec.ofNat 4 w.val) = true).image fun w =>
    min w.val ((BitVec.ofNat 4 w.val) ^^^ faceBoundary twist).toNat).card

/-- The least degree is four, with the zero character excluded. -/
theorem main : IsLeast {d : ℕ | ∃ t : Fin 16, t ≠ 0 ∧ componentDegree t = d} 4 := by
  sorry

end OMA.S_mo_355093
