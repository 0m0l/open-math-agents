import Mathlib

/-!
# Can Gröbner–Shirshov completion introduce degree-one relations?
Source: https://mathoverflow.net/questions/372127

Can a Gröbner–Shirshov basis have a degree-one leading word when every starting
relation has leading degree at least two? Three monic quadratic relations on x > y > z
generate an ideal containing minus y, whose leading word is y. Every Gröbner–Shirshov
basis of that ideal therefore has a degree-one leading word. We use the leading-word
criterion of the Lie Composition–Diamond lemma for monic subsets of the ideal.
Word coefficients are taken under the canonical Lie map into the free associative algebra.
The source page has no answers.
-/

namespace OMA.S_mo_372127

abbrev L := FreeLieAlgebra ℚ (Fin 3)

abbrev A := MonoidAlgebra ℚ (FreeMonoid (Fin 3))
noncomputable instance : LieRing A := LieRing.ofAssociativeRing

noncomputable instance : LieAlgebra ℚ A := LieAlgebra.ofAssociativeAlgebra

noncomputable def letter (i : Fin 3) : L := FreeLieAlgebra.of ℚ i

noncomputable def wordImage : L →ₗ⁅ℚ⁆ A :=
  FreeLieAlgebra.lift ℚ (fun i => MonoidAlgebra.single (FreeMonoid.of i) 1)

def degreeLex (u v : List (Fin 3)) : Prop :=
  u.length < v.length ∨ (u.length = v.length ∧ List.Lex (· < ·) u v)

noncomputable def hasLeadingWord (p : L) (w : List (Fin 3)) (a : ℚ) : Prop :=
  a ≠ 0 ∧ (wordImage p).coeff (FreeMonoid.ofList w) = a ∧
    ∀ u, (wordImage p).coeff (FreeMonoid.ofList u) ≠ 0 → u = w ∨ degreeLex u w

/-- The leading-word criterion for a monic Gröbner–Shirshov basis of a Lie ideal. -/
def IsGroebnerShirshovBasis (I : LieIdeal ℚ L) (G : Set L) : Prop :=
  G ⊆ (I : Set L) ∧
  (∀ g ∈ G, ∃ v, hasLeadingWord g v 1) ∧
  ∀ p ∈ I, ∀ w a, hasLeadingWord p w a →
    ∃ g ∈ G, ∃ v, hasLeadingWord g v 1 ∧ v <:+: w

theorem main :
    let x := letter 2
    let y := letter 1
    let z := letter 0
    let f := ⁅x, y⁆ - x
    let g := ⁅y, z⁆
    let h := ⁅x, z⁆ - y
    let I : LieIdeal ℚ L := LieSubmodule.lieSpan ℚ L ({f, g, h} : Set L)
    hasLeadingWord f [2, 1] 1 ∧
    hasLeadingWord g [1, 0] 1 ∧
    hasLeadingWord h [2, 0] 1 ∧
    -y ∈ I ∧ -y ≠ 0 ∧ hasLeadingWord (-y) [1] (-1) ∧
    ∀ G : Set L, IsGroebnerShirshovBasis I G →
      ∃ p ∈ G, ∃ w : List (Fin 3), w.length = 1 ∧ hasLeadingWord p w 1 := by
  sorry

end OMA.S_mo_372127
