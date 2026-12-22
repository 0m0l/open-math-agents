import Mathlib

/-!
# The ray class group of Q(i) modulo (1+2i) is trivial

Source: https://mathoverflow.net/questions/235491 ("The Galois side of the Norm map"), comment
(score 4) on the question: "Take K = Q(i) and m = (1+2i), then the ray class field of K modulo m
is trivial, the ray class field of Q modulo 5 is Q(√5)."

The ring of integers of Q(i) is ℤ[i], a principal ideal domain, so the ray class group of
Q(i) modulo the finite modulus m = (1+2i) is (ℤ[i]/m)^× modulo the image of the units
{±1, ±i} of ℤ[i]; by class field theory the ray class field is trivial (equal to K) exactly when
this group is trivial. Stated here is that elementary core: every unit of ℤ[i]/(1+2i) is the
class of a unit of ℤ[i], i.e. the map `Units.map` of the quotient map
`GaussianInt → GaussianInt ⧸ Ideal.span {1 + 2i}` is surjective (1 + 2i is `⟨1, 2⟩`).

Credit: @yhay81

Not stated: the class field theory step (from the ray class group to the ray class field), the
comment's claim about the ray class field of Q modulo 5, and the question itself.
-/

namespace OMA.S_mo_235491

theorem main :
    Function.Surjective
      (Units.map (Ideal.Quotient.mk (Ideal.span {(⟨1, 2⟩ : GaussianInt)}) : GaussianInt →*
        GaussianInt ⧸ Ideal.span {(⟨1, 2⟩ : GaussianInt)})) := by
  sorry

end OMA.S_mo_235491
