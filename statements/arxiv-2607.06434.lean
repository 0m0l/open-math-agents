import Mathlib

/-!
# Parity of the affine and projective groups over a prime field

Source: https://arxiv.org/abs/2607.06434, Lemma 3.4 and Lemma 3.5 (Antonio Beltrán and Fernando
Viudez, "Finite groups with simple or p-nilpotent maximal subgroups")

Let p be an odd prime.

Lemma 3.4 describes the intersection of AGL_1(p), acting naturally on the field F_p with p
elements, with the alternating group A_p: it is the semidirect product of the translation group
C_p with the group of multiplications by nonzero squares, which is cyclic of order (p - 1) / 2.

Lemma 3.5 says that PGL_2(p), acting naturally on the projective line over F_p (which has p + 1
points), is not contained in the alternating group A_{p+1}.

Modelling notes. F_p is `ZMod p`. An element of AGL_1(p) is the permutation x ↦ a * x + b of
`ZMod p` with a a unit, called `affinePerm a b` below. Lemma 3.4 is stated in the explicit form
that the paper's proof establishes, and which gives the isomorphism type C_p ⋊ C_{(p-1)/2}: the
map x ↦ a * x + b is an even permutation exactly when a is a square. The projective line is
`OnePoint (ZMod p)`, on which `GL (Fin 2) (ZMod p)` acts by fractional linear transformations
(Mathlib's `OnePoint.instGLAction`); scalar matrices act trivially, so the image of this action
in the symmetric group is the image of PGL_2(p). Lemma 3.5 says that this image is not contained
in the alternating group; equality on `OnePoint (ZMod p)` is decided classically. The theorem
is the conjunction of the two lemmas.
-/

namespace OMA.S_arxiv_2607_06434

/-- The affine map x ↦ a * x + b of `ZMod p`, with a a unit, as a permutation of `ZMod p`.
These permutations are the elements of AGL_1(p) in its natural action. -/
def affinePerm {p : ℕ} (a : (ZMod p)ˣ) (b : ZMod p) : Equiv.Perm (ZMod p) where
  toFun x := a * x + b
  invFun y := (a⁻¹ : (ZMod p)ˣ) * (y - b)
  left_inv x := by simp
  right_inv y := by simp

open scoped Classical in
theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    (∀ (a : (ZMod p)ˣ) (b : ZMod p),
      affinePerm a b ∈ alternatingGroup (ZMod p) ↔ IsSquare a) ∧
    ¬ (MulAction.toPermHom (GL (Fin 2) (ZMod p)) (OnePoint (ZMod p))).range ≤
      alternatingGroup (OnePoint (ZMod p)) := by
  sorry

end OMA.S_arxiv_2607_06434
