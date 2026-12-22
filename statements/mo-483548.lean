import Mathlib

/-!
Source: https://mathoverflow.net/questions/483548

The third question asks whether the centralizer of a torus in a connected reductive group
over the given Henselian local base is a Levi subgroup over that base. We state the claim
at a counterexample instance, following SeanC's comment. The first two questions ask
for classifications.

Take the Henselian local ring, residue field, and fraction field all equal to F₂, and
take G = GL₂. Embed the torus Res_(F₄/F₂) G_m by multiplication on F₄, in the basis
(1, t) with t² + t + 1 = 0. The companion matrix is multiplication by t. Over every
commutative F₂-algebra A, the matrices commuting with it are exactly multiplication
by elements of A[t]/(t² + t + 1): the image of 1 determines such a matrix. Invertibility
of the multiplication matrix is equivalent to the element being a unit. The polynomial
is separable, so after base change to F₄ these units form a split torus of rank two.

The centralizer below tests commutation after every further base change, as required
for the scheme centralizer. Levi subgroups of GL₂ over F₂ are GL₂ itself and the
subgroups preserving the two summands of a direct sum of two lines over F₂. This
also follows from Conrad's cocharacter description in the question: the two weights
are equal or distinct, giving the whole group or a diagonal group in an F₂-basis.
Both possibilities occur as Levi subgroups. The formulas describe their points on
all commutative F₂-algebras, with a single basis chosen over F₂ in the second case.
-/

namespace OMA.S_mo_483548

abbrev Mat₂ (A : Type) := Matrix (Fin 2) (Fin 2) A

/-- Multiplication by t in the basis (1, t) of the quadratic algebra. -/
def companion (A : Type) [CommRing A] : Mat₂ A :=
  !![0, 1; 1, 1]

/-- Points of the embedded torus on a commutative F₂-algebra A. -/
def torusPoints (A : Type) [CommRing A] : Set (Mat₂ A) :=
  {X | IsUnit X.det ∧ X * companion A = companion A * X}

/-- Points of the scheme centralizer of the torus on a commutative F₂-algebra A. -/
def centralizerPoints (A : Type) [CommRing A] : Set (Mat₂ A) :=
  {X | IsUnit X.det ∧
    ∀ (B : Type) [CommRing B] (f : A →+* B) (Y : Mat₂ B),
      Y ∈ torusPoints B → X.map f * Y = Y * X.map f}

/-- The two forms of a Levi subgroup over F₂, expressed as subfunctors of GL₂. -/
def IsLevi (L : (A : Type) → [CommRing A] → Set (Mat₂ A)) : Prop :=
  (∀ (A : Type) [CommRing A] (_ : ZMod 2 →+* A) (X : Mat₂ A),
      X ∈ L A ↔ IsUnit X.det) ∨
  ∃ P : Mat₂ (ZMod 2), IsUnit P.det ∧
    ∀ (A : Type) [CommRing A] (f : ZMod 2 →+* A) (X : Mat₂ A),
      X ∈ L A ↔ IsUnit X.det ∧
        ∃ a b : A, X * P.map f = P.map f * !![a, 0; 0, b]

theorem main : IsLevi centralizerPoints := by
  sorry

end OMA.S_mo_483548
