import Mathlib

/-!
# Local algebras of finite type over a field are Artinian

Source: https://mathoverflow.net/questions/128124 (comment thread discussing whether a local ring
of a variety is of finite type over its residue field)

In the comments, Angelo notes that the local rings that are of finite type over a field are
Artinian, and outlines the proof via Jacobson rings: a finitely generated algebra over a field
is Jacobson, so in a local ring of finite type over a field every prime ideal coincides with
the unique maximal ideal, making the ring zero-dimensional and Noetherian, hence Artinian.

Formalization conventions:
- `k` is a `Field` and `A` is a `CommRing` with `[Algebra k A]`, `[IsLocalRing A]`, and
  `[Algebra.FiniteType k A]` (in universe `Type 0`).
- The conclusion is `IsArtinianRing A`.

Not stated: the main question about Kawamata-Viehweg vanishing for excellent surfaces in
positive characteristic, nor the comment about embedding the residue field into the local ring.

Credit: @yhay81
-/

namespace OMA.S_mo_128124

/-- Every local commutative ring that is a finitely generated algebra over a field is Artinian. -/
theorem main :
    ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A]
      [IsLocalRing A] [Algebra.FiniteType k A],
      IsArtinianRing A := by
  sorry

end OMA.S_mo_128124
