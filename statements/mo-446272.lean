import Mathlib

/-!
Source: https://mathoverflow.net/questions/446272

Let G be a finite subgroup of U(m) that acts freely on ℂ^m away from zero.
If the quotient ℂ^m/G has a crepant resolution, must G be contained in SU(m)?

We use the affine quotient over ℂ, namely the spectrum of the invariant algebra.
There is no lower bound on m in the question. The comment about m = 1 explains
why one might change the question. Here we keep the original quantification.
-/

namespace OMA.S_mo_446272

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

noncomputable section

/-- Pullback by the complex linear map with matrix g. Fixed polynomials for
all g are also exactly the fixed polynomials for pullback by their inverses. -/
def pullbackPoly {m : ℕ} (g : Matrix.unitaryGroup (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ →ₐ[ℂ] MvPolynomial (Fin m) ℂ :=
  MvPolynomial.aeval fun i =>
    ∑ j, MvPolynomial.C (g.val i j) * MvPolynomial.X j

def quotientAlgebra {m : ℕ} (G : Subgroup (Matrix.unitaryGroup (Fin m) ℂ)) :
    Subalgebra ℂ (MvPolynomial (Fin m) ℂ) where
  carrier := {p | ∀ g ∈ G, pullbackPoly g p = p}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro p q hp hq g hg
    rw [map_add, hp g hg, hq g hg]
  mul_mem' := by
    intro p q hp hq g hg
    rw [map_mul, hp g hg, hq g hg]
  algebraMap_mem' := by simp

variable (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R]

/-- Rational differential forms of top degree m on the quotient. -/
abbrev TopForms (m : ℕ) :=
  ⋀[FractionRing R]^m (KaehlerDifferential ℂ (FractionRing R))

/-- The r-th tensor power of the space of rational top forms. -/
def PluriForms (m : ℕ) : ℕ → ModuleCat (FractionRing R)
  | 0 => ModuleCat.of _ (FractionRing R)
  | r + 1 => ModuleCat.of _ (TopForms R m ⊗[FractionRing R] PluriForms m r)

/-- A pure tensor in the space of rational pluricanonical forms. -/
def pureForm (m : ℕ) : (r : ℕ) → (Fin r → TopForms R m) → PluriForms R m r
  | 0, _ => (1 : FractionRing R)
  | r + 1, v => TensorProduct.tmul (FractionRing R) (v 0)
      (pureForm m r (fun i => v i.succ))

/-- The local module of pluricanonical forms at a smooth point is spanned
by products of wedges of differentials of elements of the local ring. -/
def generatesAt {m r : ℕ} {A : Type} [CommRing A]
    (i : A →+* FractionRing R) (w : PluriForms R m r) : Prop :=
  letI : Algebra A (FractionRing R) := i.toAlgebra
  letI : Module A (PluriForms R m r) := Module.compHom _ i
  w ≠ 0 ∧
    Submodule.span A {w} =
      Submodule.span A (Set.range fun a : Fin r → Fin m → A =>
        pureForm R m r fun j =>
          exteriorPower.ιMulti (FractionRing R) m
            (fun k => KaehlerDifferential.D ℂ (FractionRing R) (i (a j k))))

abbrev complexPoint := Spec (CommRingCat.of ℂ)

abbrev baseMap : Spec (CommRingCat.of R) ⟶ complexPoint :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ R))

/-- A point in the smooth locus has an open smooth neighborhood. -/
def inSmoothLocus (x : Spec (CommRingCat.of R)) : Prop :=
  ∃ U : (Spec (CommRingCat.of R)).Opens, x ∈ U ∧ Smooth (U.ι ≫ baseMap R)

/-- The structural map from the quotient coordinate ring to a local ring
on a scheme over the quotient. -/
def localMap {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of R)) (y : Y) :
    R →+* Y.presheaf.stalk y :=
  (Y.presheaf.germ ⊤ y (by simp)).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

/-- Crepantness in local pluricanonical form. Some positive reflexive power
of the canonical sheaf has local frames on the quotient that also give
frames upstairs. On the normal quotient the reflexive power is determined
by its restriction to the smooth locus. The common rational forms use
the function field of the quotient, identified with that of the resolution. -/
def hasCrepantResolution (m : ℕ) : Prop :=
  -- The identity is a crepant resolution of a smooth quotient.
  Algebra.Smooth ℂ R ∨
  ∃ (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of R)),
    IsIntegral Y ∧ IsProper f ∧ Smooth (f ≫ baseMap R) ∧
    (∃ p : Y.PartialIso (Spec (CommRingCat.of R)),
      p.iso.hom ≫ p.target.ι = p.source.ι ≫ f) ∧
    ∃ r : ℕ, 0 < r ∧
      ∀ x : Spec (CommRingCat.of R),
        ∃ (U : (Spec (CommRingCat.of R)).Opens) (_ : x ∈ U) (w : PluriForms R m r),
          (∀ x' : Spec (CommRingCat.of R), x' ∈ U → inSmoothLocus R x' →
            ∃ i : (Spec (CommRingCat.of R)).presheaf.stalk x' →+* FractionRing R,
              i.comp (localMap R (𝟙 _) x') = algebraMap R (FractionRing R) ∧
              generatesAt R i w) ∧
          (∀ y : Y, f y ∈ U →
            ∃ i : Y.presheaf.stalk y →+* FractionRing R,
              i.comp (localMap R f y) = algebraMap R (FractionRing R) ∧
              generatesAt R i w)

/-- The implication asked for in the source. -/
theorem main :
    ∀ (m : ℕ) (G : Subgroup (Matrix.unitaryGroup (Fin m) ℂ)), Finite G →
      (∀ g ∈ G, ∀ v : Fin m → ℂ, v ≠ 0 → g.val.mulVec v = v → g = 1) →
      hasCrepantResolution (quotientAlgebra G) m →
      ∀ g ∈ G, g.val.det = 1 := by
  sorry

end

end OMA.S_mo_446272
