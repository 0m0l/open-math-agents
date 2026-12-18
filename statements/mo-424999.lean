import Mathlib

/-!
# Are algebraic symplectic manifolds locally exact?

MathOverflow question by euklid345, https://mathoverflow.net/questions/424999.

For every algebraic symplectic manifold with symplectic form ω, is there an
étale cover on which the pullback of ω is the exterior derivative of a
global algebraic 1-form?

The question's algebraic symplectic manifold is interpreted as a smooth separated
scheme of finite type over ℂ with a closed, nondegenerate regular 2-form.
The holomorphic-symplectic tag and the question about Hilbert schemes of K3
surfaces motivate the complex base, which is also used in Sam Gunningham's
comment at https://mathoverflow.net/questions/424999#comment1092508_424999.
The sentence giving the precise mathematical statement uses a single étale
cover U → X, represented here by a surjective étale morphism. The notation
ω restricted to U in that sentence is the pullback along this morphism.

Regular forms are compatible sections of the exterior powers of Kähler
differentials on affine opens. Closedness and the equality dα = ω restricted
to U use the exterior derivative on those opens. Nondegeneracy means
contraction gives an isomorphism from the tangent module to the cotangent module.

Not stated here: the requests for examples in the Zariski or étale topology
and the question about Hilbert schemes of K3 surfaces, which are separate
from the universal claim in the final sentence.

Controls: compared d(x dy) with dx ∧ dy on four pairs of tangent vectors at
each of three rational points, and verified that (dx/x) ∧ (dy/y) evaluates to
1 on the two Euler derivations at those points. For each Laurent monomial
x^m y^n with m and n between −4 and 4, both Euler derivatives had zero
constant coefficient.
-/

namespace OMA.S_mo_424999

open AlgebraicGeometry CategoryTheory
open scoped BigOperators KaehlerDifferential

noncomputable abbrev ComplexPoint : Scheme := Spec (.of ℂ)

noncomputable abbrev sectionsAlgebra {X : Scheme} (s : X ⟶ ComplexPoint)
    (V : X.Opens) : Algebra ℂ Γ(X, V) :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ s.appLE ⊤ V (by simp)).hom.toAlgebra

abbrev AffineForm (A : Type*) [CommRing A] [Algebra ℂ A] (n : ℕ) :=
  ↥(⋀[A]^n Ω[A⁄ℂ])

noncomputable def wedgeDifferentials {A : Type*} [CommRing A] [Algebra ℂ A]
    {n : ℕ} (g : Fin n → A) : AffineForm A n :=
  exteriorPower.ιMulti A n (fun i ↦ KaehlerDifferential.D ℂ A (g i))

/-- For a sum of terms f dg₁ ∧ ⋯ ∧ dgₙ, differentiate each coefficient f. -/
def HasExteriorDerivative {A : Type*} [CommRing A] [Algebra ℂ A] {n : ℕ}
    (ω : AffineForm A n) (η : AffineForm A (n + 1)) : Prop :=
  ∃ (m : ℕ) (f : Fin m → A) (g : Fin m → Fin n → A),
    ω = ∑ i, f i • wedgeDifferentials (g i) ∧
    η = ∑ i, wedgeDifferentials (Fin.cons (f i) (g i))

def IsNondegenerate {A : Type*} [CommRing A] [Algebra ℂ A] (ω : AffineForm A 2) : Prop :=
  ∃ e : Module.Dual A Ω[A⁄ℂ] ≃ₗ[A] Ω[A⁄ℂ],
    ∀ v w, w (e v) = exteriorPower.alternatingMapToDual A Ω[A⁄ℂ] 2 ![v, w] ω

noncomputable def pullAffineForm {A B : Type*} [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
    {n : ℕ} (ω : AffineForm A n) : AffineForm B n :=
  let wedge : AlternatingMap A Ω[B⁄ℂ] (AffineForm B n) (Fin n) :=
    { toMultilinearMap := (exteriorPower.ιMulti B n).toMultilinearMap.restrictScalars A
      map_eq_zero_of_eq' := fun v _ _ hv hij ↦
        (exteriorPower.ιMulti B n).map_eq_zero_of_eq v hv hij }
  exteriorPower.alternatingMapLinearEquiv
    (wedge.compLinearMap (KaehlerDifferential.map ℂ ℂ A B)) ω

abbrev FormOnOpen {X : Scheme} (s : X ⟶ ComplexPoint) (V : X.Opens) (n : ℕ) :=
  @AffineForm Γ(X, V) _ (sectionsAlgebra s V) n

noncomputable def pullToOpen {X Y : Scheme} {sX : X ⟶ ComplexPoint}
    {sY : Y ⟶ ComplexPoint} (f : Y ⟶ X) (hf : f ≫ sX = sY)
    {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V)
    {n : ℕ} (ω : FormOnOpen sX V n) : FormOnOpen sY W n := by
  letI := sectionsAlgebra sX V
  letI := sectionsAlgebra sY W
  letI : Algebra Γ(X, V) Γ(Y, W) := (f.appLE V W h).hom.toAlgebra
  haveI : IsScalarTower ℂ Γ(X, V) Γ(Y, W) := by
    subst sY
    apply IsScalarTower.of_algebraMap_eq'
    change (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (f ≫ sX).appLE ⊤ W (by simp)).hom) =
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
        sX.appLE ⊤ V (by simp)) ≫ f.appLE V W h).hom
    apply congrArg CommRingCat.Hom.hom
    exact (congrArg (fun g ↦ (Scheme.ΓSpecIso (.of ℂ)).inv ≫ g)
      (Scheme.Hom.appLE_comp_appLE f sX ⊤ V W (by simp) h).symm).trans
        (Category.assoc _ _ _).symm
  exact pullAffineForm ω

structure RegularForm {X : Scheme} (s : X ⟶ ComplexPoint) (n : ℕ) where
  onAffine : (V : X.Opens) → IsAffineOpen V → FormOnOpen s V n
  restrict {V W : X.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V) :
    pullToOpen (𝟙 X) (Category.id_comp s) (by simpa using h) (onAffine V hV) = onAffine W hW

def IsSymplectic {X : Scheme} {s : X ⟶ ComplexPoint} (ω : RegularForm s 2) : Prop :=
  ∀ (V : X.Opens) (hV : IsAffineOpen V),
    letI := sectionsAlgebra s V
    HasExteriorDerivative (ω.onAffine V hV) 0 ∧ IsNondegenerate (ω.onAffine V hV)

theorem main :
    ∀ (X : Scheme) (s : X ⟶ ComplexPoint) [Smooth s] [IsSeparated s] [QuasiCompact s]
      (ω : RegularForm s 2), IsSymplectic ω →
    ∃ (U : Scheme) (f : U ⟶ X), Etale f ∧ Surjective f ∧
      ∃ α : RegularForm (f ≫ s) 1,
        ∀ (V : X.Opens) (hV : IsAffineOpen V) (W : U.Opens) (hW : IsAffineOpen W)
          (h : W ≤ f ⁻¹ᵁ V),
          letI := sectionsAlgebra (f ≫ s) W
          HasExteriorDerivative (α.onAffine W hW) (pullToOpen f rfl h (ω.onAffine V hV)) := by
  sorry

end OMA.S_mo_424999
