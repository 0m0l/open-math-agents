import Mathlib

/-!
# Normality for non-noetherian schemes

Source: https://mathoverflow.net/questions/87044
Asked by Alexander Braverman.
Credit: @evnsnclr

For a formally smooth morphism of schemes π : X → Y with Y Noetherian and normal,
every regular function on the inverse image of an open U ⊆ Y whose complement has
codimension at least two extends to a global regular function on X.

The sentence specifying a formally smooth morphism of schemes uses formal smoothness
in the infinitesimal lifting sense, expressed by its equivalent affine-open criterion
(Stacks Project, https://stacks.math.columbia.edu/tag/02GZ, Lemma 37.11.10).
The sentence assuming Y is Noetherian and normal uses Mathlib's scheme-level
Noetherian condition and requires each local ring of Y to be an integrally closed
domain. For the sentence on the complement of U, the codimension of each point
outside U is its coheight in the specialization order, equivalently the Krull dimension
of its local ring. The last two sentences ask for a global section whose restriction
is the given section over the inverse image.

Controls compared the open and its codimension condition against the whole-base open,
a field base, and the complement of the origin in the affine plane. The whole-base open
has empty complement. The only point of a field base has codimension zero, so the open
must be the whole base. In the affine-plane case the excluded origin has codimension two. In that example, for the identity and the
projection from the affine line over the base, we enumerated Laurent exponent pairs
in [-4, 4]², with fiber exponents 0 through 4 for the projection. The monomials
allowed in both localizations at the two base coordinates were exactly the global
polynomial monomials in the tested range (25 for the identity and 125 for the
projection).
-/

namespace OMA.S_mo_87044

open AlgebraicGeometry CategoryTheory

universe u

/-- The affine-open criterion for formal smoothness of a morphism of schemes. -/
def FormallySmooth {X Y : Scheme.{u}} (π : X ⟶ Y) : Prop :=
  ∀ (V : Y.Opens), IsAffineOpen V → ∀ (W : X.Opens), IsAffineOpen W →
    ∀ (h : W ≤ π ⁻¹ᵁ V), (π.appLE V W h).hom.FormallySmooth

/-- A scheme is normal when each stalk is an integrally closed domain. -/
def NormalScheme (Y : Scheme.{u}) : Prop :=
  ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y)

theorem main :
    ∀ (X Y : Scheme.{u}) (π : X ⟶ Y) (_ : FormallySmooth π)
      [IsNoetherian Y] (_ : NormalScheme Y) (U : Y.Opens)
      (_ : ∀ y : Y, y ∉ U → 2 ≤ Order.coheight y)
      (f : Γ(X, π ⁻¹ᵁ U)),
      ∃ g : Γ(X, ⊤), (X.presheaf.map (homOfLE (le_top : π ⁻¹ᵁ U ≤ ⊤)).op) g = f := by
  sorry

end OMA.S_mo_87044
