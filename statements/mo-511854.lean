import Mathlib

/-!
The zero-section square in Fulton's Intersection Theory, Corollary 6.5.

Source: https://mathoverflow.net/questions/511854

The question asks which Cartesian square has the section `s : X → E` along
the bottom and its zero scheme `Z(s)` at the upper left. The answer uses the
zero section `z : X → E` on the right. The upper right is `X`, and both
maps from `Z(s)` to `X` are the zero-scheme inclusion. The left arrow is
proper, as the base change of the closed immersion `z`. The square holds
for any two sections of a common projection, including any vector bundle rank.

Fulton's Theorem 6.2(a) in this square compares `i_*s^!_z(β)` with
`s^*(z_*β)`, for `β ∈ A_k(X)`. Thus the upper refined pullback has source
`A_k(X)`. The printed claim that every `α ∈ A_k(E)` has a class on `Z(s)`
pushing to `(π^*)⁻¹(α)` fails. Take the trivial line over `Spec ℚ`, the
constant section `1`, and `k = d = 1`. The zero scheme is empty. Its
degree-zero Chow group is free abelian on its empty set of points. The
degree-zero Chow group of the base point is `ℤ` by degree. In both cases
there are no one-dimensional integral subschemes to give relations. By the
flat pullback isomorphism in the first part of the corollary, the image of
`1` has inverse image `1`, and no class on the empty zero scheme can push
forward to `1`. The statement uses only this given flat pullback isomorphism
and the two explicit degree-zero Chow groups for the counterexample.
-/

namespace OMA.S_mo_511854

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable def zeroScheme {X E : Scheme} (s z : X ⟶ E) : Scheme :=
  equalizer s z

noncomputable def zeroInclusion {X E : Scheme} (s z : X ⟶ E) :
    zeroScheme s z ⟶ X :=
  equalizer.ι s z

noncomputable def point : Scheme :=
  Spec (CommRingCat.of ℚ)

noncomputable def line : Scheme :=
  Spec (CommRingCat.of (Polynomial ℚ))

noncomputable def lineProjection : line ⟶ point :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

noncomputable def constantSection (a : ℚ) : point ⟶ line :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))

theorem main :
    (∀ (X E : Scheme) (π : E ⟶ X) (s z : X ⟶ E),
      s ≫ π = 𝟙 X → z ≫ π = 𝟙 X →
      IsPullback (zeroInclusion s z) (zeroInclusion s z) z s ∧
        (IsClosedImmersion z → IsProper (zeroInclusion s z))) ∧
    ((∀ a : ℚ, constantSection a ≫ lineProjection = 𝟙 point) ∧
      IsEmpty (zeroScheme (constantSection 1) (constantSection 0)) ∧
      ∀ (A : Type) [AddCommGroup A] (flatPull : ℤ ≃+ A)
        (push : (zeroScheme (constantSection 1) (constantSection 0) →₀ ℤ) →+ ℤ),
        ¬ ∃ β, push β = flatPull.symm (flatPull 1)) := by
  sorry

end OMA.S_mo_511854
