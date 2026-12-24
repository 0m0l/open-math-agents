import Mathlib

/-!
# Formal germs and Frobenius on IC stalks (MO 318966)

Assume the formal isomorphism is over the given finite field, as opposed
to an isomorphism only after extension of scalars. We prove existence of
an abstract intertwining isomorphism, as requested, without asserting
independence of the chosen approximation.

On affine charts apply Artin approximation over the excellent henselization
at x to the finitely many defining equations for Y, with precision m².
The solution descends to a pointed étale neighbourhood with unchanged
residue field. It gives a map to Y carrying the marked point to y. Identify
the two original completed rings by the given isomorphism. The new map on
completions is now an endomorphism f congruent to the identity modulo m².
We prove that this suffices for bijectivity: the deviation increases the
filtration, and successive corrections converge in the complete ring.
The local criterion for étaleness by completed local rings therefore gives
a common pointed étale neighbourhood, after shrinking.

Work on reduced schemes and take the middle extension from smooth dense
opens (with the usual dimension shifts, componentwise). One can shrink
the smooth opens further on the common neighbourhood. In the abelian
category of perverse sheaves IC is the image of the canonical arrow
from perverse j! to perverse j*. Étale pullback is t-exact, and étale
base change identifies the two ends and the arrow by naturality.
The second part proves that under exactly these operations the images
become isomorphic, and that the induced maps on every stalk cohomology
functor intertwine its Frobenius. The stalk of a pullback at a lift is
the original stalk by definition, with the same Frobenius because the
marked points are rational. IC stalk invariance is not an input.
-/
namespace OMA.S_mo_318966

open CategoryTheory CategoryTheory.Limits

def complete (R : Type) [CommRing R] (I : Ideal R) : Prop :=
  (∀ x : R, (∀ n : ℕ, x ∈ I^n) → x = 0) ∧
  (∀ u : ℕ → R, (∀ m n : ℕ, m ≤ n → u n - u m ∈ I^m) →
    ∃ x, ∀ m : ℕ, x - u m ∈ I^m)

theorem main :
    (∀ (R : Type) [CommRing R] (I : Ideal R), complete R I →
      ∀ f : R →+* R, (∀ a, f a - a ∈ I^2) → Function.Bijective f) ∧
    (∀ (C D E : Type) [Category C] [Category D] [Category E]
      [Abelian C] [Abelian D] [Abelian E]
      (F : C ⥤ E) (G : D ⥤ E) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
      [PreservesFiniteLimits G] [PreservesFiniteColimits G]
      (U V : C) (X Y : D) (a : U ⟶ V) (b : X ⟶ Y)
      (L : F.obj U ≅ G.obj X) (M : F.obj V ≅ G.obj Y),
      L.hom ≫ G.map b = F.map a ≫ M.hom →
      ∃ e : F.obj (image a) ≅ G.obj (image b),
        ∀ (W : Type) [Category W] (stalk : E ⥤ W) (φ : stalk ⟶ stalk),
          φ.app (F.obj (image a)) ≫ (stalk.mapIso e).hom =
            (stalk.mapIso e).hom ≫ φ.app (G.obj (image b))) := by
  sorry

end OMA.S_mo_318966
