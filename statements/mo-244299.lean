import Mathlib

/-!
# Is it clear that `y^3 = f(x)` has bad reduction at `3`?

Source: https://mathoverflow.net/questions/244299
Credit: @SirMacke

Question: let `C` be the curve given affinely by `y^3 = f(x)` (absolutely irreducible, `f` without
multiple roots). Does `C` have bad reduction at `p = 3`, i.e. is there NO model of `C` with good
reduction at `3`?

Conventions, from the asker's comments on the source page:
* the base field is `ℚ` ("Let's just work over ℚ, for simplicity"), so `f ∈ ℚ[x]`;
* `deg f ≥ 4` ("You may also assume deg(f) ≥ 4 to avoid trivial cases"; then `C` has genus ≥ 2);
* "no multiple roots" is `Squarefree f` (in characteristic 0 this is separability). A squarefree
  nonconstant `f` is not a cube in `ℚ̄(x)`, so `y^3 - f` is absolutely irreducible.

`C` stands for the smooth projective curve with function field
`ℚ(C) = Frac(ℚ[x][y] / (y^3 - f))`. A smooth proper integral curve over `ℚ` is determined by its
function field, so "a model of `C` with good reduction at `3`" means a smooth proper scheme `X`
over `ℤ_(3)` whose generic fiber `X ×_{ℤ_(3)} Spec ℚ` is integral with function field isomorphic
to `ℚ(C)`. The generic point is `Spec (FractionRing ℤ_(3)) → Spec ℤ_(3)`, and `FractionRing ℤ_(3)`
is `ℚ`. A ring isomorphism of function fields is automatically `ℚ`-linear (characteristic 0).
-/

open AlgebraicGeometry CategoryTheory Limits Polynomial

namespace OMA.S_mo_244299

/-- The prime ideal `(3)` of `ℤ`. -/
abbrev P3 : Ideal ℤ := Ideal.span {3}

instance : P3.IsPrime := (Ideal.span_singleton_prime (by norm_num)).2 Int.prime_three

/-- The local ring `ℤ_(3)`. -/
abbrev Z3 := Localization.AtPrime P3

/-- The inclusion of the generic point `Spec ℚ → Spec ℤ_(3)` (with `ℚ = FractionRing ℤ_(3)`). -/
noncomputable abbrev genericPoint :
    Spec (CommRingCat.of (FractionRing Z3)) ⟶ Spec (CommRingCat.of Z3) :=
  Spec.map (CommRingCat.ofHom (algebraMap Z3 (FractionRing Z3)))

/-- The coordinate ring `ℚ[x][y] / (y^3 - f(x))` of the affine curve `y^3 = f(x)`. -/
abbrev curveRing (f : ℚ[X]) := AdjoinRoot (X ^ 3 - C f : ℚ[X][X])

theorem main :
    ∀ f : ℚ[X], Squarefree f → 4 ≤ f.natDegree →
      ¬ ∃ (𝒳 : Scheme) (π : 𝒳 ⟶ Spec (CommRingCat.of Z3)),
        Smooth π ∧ IsProper π ∧
        ∃ (_ : IsIntegral (pullback π genericPoint)),
          Nonempty (FractionRing (curveRing f) ≃+* (pullback π genericPoint).functionField) := by
  sorry

end OMA.S_mo_244299
