import Mathlib

/-!
# Is the natural map from the free Lie algebra to the free associative algebra injective?

Source: https://mathoverflow.net/questions/396680 (Oliver Nash, 2 July 2021)
Credit: @sobrien032

> Can someone provide an example of a ring $R$ (and set $X$) for which $\rho$ fails to be injective?

`main` states that such a ring and set exist, as asked in the body of the question.

Conventions:
* `R` has a unital `CommRing` structure and is `Nontrivial`, so that zero and one are distinct.
  There is no restriction on characteristic.
* `X` is the type of elements of the generating set, with no finiteness or nonemptiness
  assumption. The ring and generator types have independent universe levels.
* `L` and `A` are Mathlib's `FreeLieAlgebra R X` and `FreeAlgebra R X`. The latter is
  unital and associative, and `LieRing.ofAssociativeRing` equips it with the bracket
  `[a,b] = a*b - b*a`. The Lie homomorphism `rho` is the universal lift of
  `FreeAlgebra.ι R`, the canonical inclusion of generators into `A`.
* The three observations about the image of the map and the characteristic-zero case
  are background for the existence question.
-/

namespace OMA.S_mo_396680

universe u v

/-- The homomorphism induced by the associative algebra's generators. -/
noncomputable def rho (R : Type u) [CommRing R] (X : Type v) :
    letI : LieRing (FreeAlgebra R X) := LieRing.ofAssociativeRing
    FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X := by
  letI : LieRing (FreeAlgebra R X) := LieRing.ofAssociativeRing
  exact FreeLieAlgebra.lift R (FreeAlgebra.ι R)

theorem main : ∃ (R : Type u) (X : Type v) (ring : CommRing R),
    letI : CommRing R := ring
    Nontrivial R ∧ ¬ Function.Injective (rho R X) := by
  sorry

end OMA.S_mo_396680
