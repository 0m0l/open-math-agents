import Mathlib

/-!
# Is it always true that the complement of an ample divisor is affine?

Source: https://mathoverflow.net/questions/466333 (Kheled-zâram, 3 March 2024)
Credit: @sobrien032

Question (MathOverflow 466333).

> Consider a proper and integral scheme $X\rightarrow\operatorname{Spec}(A)$ over a Noetherian ring $A$ and $D\in\operatorname{Div}(X)$ an effective ample Cartier divisor on $X$. Is it true that its complement $X\setminus\operatorname{Supp}(D)$ is affine? If not, then what would be the necessary conditions on $A$ that would make it true?

`main` states the affirmative answer for every commutative Noetherian base ring.

Conventions and definitions.

* Properness is a property of the structure morphism to `Spec A`. Integrality is a property of
  `X`. The conclusion concerns the open subscheme with the restricted structure sheaf.
* An effective Cartier divisor is given by its quasi-coherent ideal `I`. Locally on an affine
  open `W`, `IsLocalEquation I W a` says that `a` generates the ideal and is a non-zero-divisor.
  `IsEffectiveCartier I` asks for such a neighborhood at each point. The unit ideal is allowed
  and gives the zero Cartier divisor. The support is the closed set defined by `I`.
* Write `U` for the complement. The canonical section of `𝒪_X(D)` trivializes that line bundle
  over `U`. In this trivialization a global section of `𝒪_X(nD)` is represented by a regular
  function `r` on `U`. For a local equation `a` on `W`, its coefficient `t` in the local
  generator `a⁻ⁿ` restricts on `W ∩ U` to `r * a^n`. This is the extension condition in
  `IsSection`. The coefficients are unique on these affine charts since localization at a
  non-zero-divisor is injective. They agree under the line bundle transition maps, as can be
  checked on affine refinements of overlaps. The open `V` is the section's nonvanishing locus,
  which meets each chart in the basic open of `t`.
* `IsAmple` is the usual basis definition of ampleness of `𝒪_X(D)` by affine nonvanishing
  opens of global sections of strictly positive powers. Over an affine base the absolute and
  relative readings of ampleness agree.
* The question about further restrictions on `A` is conditional on a negative answer.
  The universal quantifier over Noetherian rings gives the affirmative answer without further
  conditions and includes the Dedekind and discrete valuation ring cases. The background links
  and the discussion of possible proof methods add no mathematical hypotheses.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace OMA.S_mo_466333

variable {X : Scheme.{u}}

/-- A regular generator of the divisor ideal on an affine open. -/
def IsLocalEquation (I : X.IdealSheafData) (W : X.affineOpens) (a : Γ(X, W.1)) : Prop :=
  I.ideal W = Ideal.span {a} ∧ a ∈ nonZeroDivisors Γ(X, W.1)

/-- The ideal of an effective Cartier divisor. -/
def IsEffectiveCartier (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (W : X.affineOpens) (a : Γ(X, W.1)), x ∈ W.1 ∧ IsLocalEquation I W a

/-- The open complement of the divisor support. -/
def complement (I : X.IdealSheafData) : X.Opens :=
  ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩

/-- The section represented by a regular function on the complement and its nonvanishing open. -/
def IsSection (I : X.IdealSheafData) (n : ℕ) (r : Γ((complement I : Scheme), ⊤))
    (V : X.Opens) : Prop :=
  ∀ (W : X.affineOpens) (a : Γ(X, W.1)), IsLocalEquation I W a →
    let U := complement I
    let W' := U.ι ⁻¹ᵁ W.1
    ∃ t : Γ(X, W.1), X.basicOpen t = V ⊓ W.1 ∧
      U.ι.app W.1 t =
        U.toScheme.presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op r * (U.ι.app W.1 a) ^ n

/-- Affine nonvanishing opens of sections of positive powers form a basis. -/
def IsAmple (I : X.IdealSheafData) : Prop :=
  ∀ (O : X.Opens) (x : X), x ∈ O →
    ∃ (V : X.Opens) (n : ℕ) (r : Γ((complement I : Scheme), ⊤)),
      x ∈ V ∧ V ≤ O ∧ IsAffineOpen V ∧ 0 < n ∧ IsSection I n r V

theorem main : ∀ (A : Type u) [CommRing A] [IsNoetherianRing A]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)),
    IsProper f → IsIntegral X → ∀ I : X.IdealSheafData,
      IsEffectiveCartier I → IsAmple I → IsAffine (complement I : Scheme) := by
  sorry

end OMA.S_mo_466333
