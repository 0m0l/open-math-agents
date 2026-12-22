import Mathlib

/-!
# A flag variety whose homogeneous coordinate ring is not factorial

The full flag variety of SL₂ × SL₂ over ℂ is ℙ¹ × ℙ¹. Under the Segre
embedding its homogeneous coordinate ring is the image of the substitution
sending the four projective coordinates to the four products xᵢ yⱼ.
https://mathoverflow.net/questions/425323
-/

namespace OMA.S_mo_425323

open MvPolynomial

abbrev Ambient := MvPolynomial (Bool ⊕ Bool) ℂ

noncomputable def segreMonomial (ij : Bool × Bool) : Ambient :=
  X (Sum.inl ij.1) * X (Sum.inr ij.2)

noncomputable def segreRing : Subalgebra ℂ Ambient :=
  Algebra.adjoin ℂ (Set.range segreMonomial)

theorem main : ¬ UniqueFactorizationMonoid segreRing := by
  sorry

end OMA.S_mo_425323
