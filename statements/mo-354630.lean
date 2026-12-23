import Mathlib

/-!
# Conjugation in finite simple classical groups
Source: https://mathoverflow.net/questions/354630

This gives a counterexample to the post's implication from larger-group
automorphism-conjugacy to smaller-group automorphism-conjugacy. The two
groups are PSL(3,5) and PSL(4,5) and the embedding is the standard block
embedding. The statement proves the center of SL(3,5) is trivial so the
smaller group can be represented by its special linear matrices. Both
named PSL groups are simple by the usual simplicity theorem for PSL.

The two matrices become conjugate after a central scalar in the larger
group. Their centralizers in the smaller group differ in commutativity.
This settles the requested counterexample and gives no classification for
the other classical families. The page discusses natural embeddings and
inner-conjugacy examples. Its posted answer treats the reverse direction.
-/

namespace OMA.S_mo_354630

open Matrix MatrixGroups

abbrev blockIndex : Fin 3 ⊕ Fin 1 ≃ Fin 4 := finSumFinEquiv

/-- The standard upper-left block embedding of special linear matrices. -/
def block : SL(3, ZMod 5) →* SL(4, ZMod 5) where
  toFun A :=
    ⟨reindex blockIndex blockIndex (fromBlocks A.val 0 0 1), by
      rw [det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
      exact A.property⟩
  map_one' := by
    apply Subtype.ext
    change reindexRingEquiv (ZMod 5) blockIndex (fromBlocks 1 0 0 1) = 1
    rw [fromBlocks_one, map_one]
  map_mul' A B := by
    apply Subtype.ext
    change reindexRingEquiv (ZMod 5) blockIndex (fromBlocks (A.val * B.val) 0 0 1) =
      reindexRingEquiv (ZMod 5) blockIndex (fromBlocks A.val 0 0 1) *
      reindexRingEquiv (ZMod 5) blockIndex (fromBlocks B.val 0 0 1)
    rw [← map_mul, fromBlocks_multiply]
    simp

/-- Block embedding followed by the quotient by scalar matrices in degree four. -/
def projectiveBlock : SL(3, ZMod 5) →* PSL(4, ZMod 5) :=
  (QuotientGroup.mk' _).comp block

theorem main :
    Subgroup.center (SL(3, ZMod 5)) = ⊥ ∧ Function.Injective projectiveBlock ∧
    ∃ x y : SL(3, ZMod 5),
      (∃ T : MulAut (PSL(4, ZMod 5)), T (projectiveBlock x) = projectiveBlock y) ∧
      ¬ ∃ t : MulAut (SL(3, ZMod 5)), t x = y := by
  sorry

end OMA.S_mo_354630
