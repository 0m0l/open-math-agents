import Mathlib

/-!
# Projective-space mapping orbit sets do not determine a variety

Source: https://mathoverflow.net/questions/297531/spaces-of-maps-to-from-projective-spaces-as-invariants-of-varieties

The final question asks about the strength of these orbit sets as invariants.
For regular maps, take the two indicated principal open curves in the affine
line over the real quadratic field. They are nonisomorphic over the base even
though for every n both orbit sets are in bijection. The equivalence relation
uses all base-preserving automorphisms of the standard projective space.
-/
namespace MO297531

abbrev Quad := QuadraticAlgebra ℚ 2 0

private def rat_sq_ne_two (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have hs : Irrational (Real.sqrt ((2 : ℚ) : ℝ)) := by
    simpa using irrational_sqrt_two
  exact (irrational_sqrt_ratCast_iff_of_nonneg (q := (2 : ℚ)) (by norm_num)).mp hs
    ⟨r, by simpa only [pow_two] using h.symm⟩

instance quadFact : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) :=
  ⟨fun r => by simpa using rat_sq_ne_two r⟩

def d : Quad := QuadraticAlgebra.omega

end MO297531

/-!
Projective space over a field and the behavior of its structural map under a
field automorphism. The projective scheme is the Proj of the polynomial ring
with one degree-one variable for each homogeneous coordinate.
-/

open CategoryTheory AlgebraicGeometry

namespace ProjectiveInvariant

universe u

variable (k : Type u) [Field k]

noncomputable section

abbrev grading (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

local instance (n : ℕ) : GradedAlgebra (grading k n) := MvPolynomial.gradedAlgebra

private def degreeZeroIso (n : ℕ) : k ≃+* grading k n 0 where
  toFun a := ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
  invFun p := MvPolynomial.coeff 0 p.1
  left_inv a := MvPolynomial.coeff_zero_C a
  right_inv p := Subtype.ext
    ((MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := p.1)).1
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := p.1)).2 p.2)).symm
  map_add' a b := Subtype.ext (map_add MvPolynomial.C a b)
  map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)

abbrev constants (n : ℕ) : k →+* grading k n 0 :=
  (degreeZeroIso k n).toRingHom

/-- The standard projective space of dimension `n` as a scheme over `Spec k`. -/
def projectiveObject (n : ℕ) : Over (Spec (CommRingCat.of k)) :=
  Over.mk (Proj.toSpecZero (grading k n) ≫ Spec.map (CommRingCat.ofHom (constants k n)))

end

end ProjectiveInvariant

open AlgebraicGeometry CategoryTheory Polynomial MO297531
open scoped TensorProduct

namespace ProjectiveInvariant

noncomputable abbrev removalMinus : Polynomial Quad := X ^ 2 - C d
noncomputable abbrev removalPlus : Polynomial Quad := X ^ 2 + C d

abbrev affineRing (f : Polynomial Quad) := Localization.Away f

noncomputable def affineOver (f : Polynomial Quad) : Over (Spec (.of Quad)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap Quad (affineRing f))))

noncomputable abbrev affineMinus := affineOver removalMinus
noncomputable abbrev affinePlus := affineOver removalPlus

noncomputable def affineOpen (f : Polynomial Quad) :
    (affineOver f).left ⟶ Spec (.of (Polynomial Quad)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial Quad) (affineRing f)))

end ProjectiveInvariant

open CategoryTheory

namespace ProjectiveInvariant

universe v u

variable {C : Type u} [Category.{v} C]

def preOrbitSetoid (P X : C) : Setoid (P ⟶ X) where
  r f g := ∃ a : P ≅ P, a.hom ≫ f = g
  iseqv := by
    constructor
    · intro f
      exact ⟨Iso.refl P, by simp⟩
    · rintro f g ⟨a, h⟩
      exact ⟨a.symm, by rw [← h]; simp⟩
    · rintro f g h ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨b.trans a, ?_⟩
      simpa [Category.assoc, ha] using hb

def postOrbitSetoid (X P : C) : Setoid (X ⟶ P) where
  r f g := ∃ a : P ≅ P, f ≫ a.hom = g
  iseqv := by
    constructor
    · intro f
      exact ⟨Iso.refl P, by simp⟩
    · rintro f g ⟨a, h⟩
      exact ⟨a.symm, by rw [← h]; simp⟩
    · rintro f g h ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨a.trans b, ?_⟩
      rw [Iso.trans_hom, ← Category.assoc, ha, hb]

abbrev mapsFrom (P X : C) := Quotient (preOrbitSetoid P X)
abbrev mapsTo (X P : C) := Quotient (postOrbitSetoid X P)

end ProjectiveInvariant

namespace OMA.S_mo_297531

open AlgebraicGeometry CategoryTheory MO297531 ProjectiveInvariant

theorem main :
    GeometricallyIntegral affinePlus.hom ∧ GeometricallyIntegral affineMinus.hom ∧
      LocallyOfFiniteType affinePlus.hom ∧ LocallyOfFiniteType affineMinus.hom ∧
      IsEmpty (affinePlus ≅ affineMinus) ∧
      ∀ n : ℕ,
        Nonempty (mapsFrom (projectiveObject Quad n) affinePlus ≃
          mapsFrom (projectiveObject Quad n) affineMinus) ∧
        Nonempty (mapsTo affinePlus (projectiveObject Quad n) ≃
          mapsTo affineMinus (projectiveObject Quad n)) := by
  sorry

end OMA.S_mo_297531
