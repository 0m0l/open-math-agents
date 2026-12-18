import Mathlib

/-!
# Prime-to-residue-characteristic Brauer coranks over p-adic fields

Source: https://mathoverflow.net/questions/331481

The first question asks whether the ℓ-primary corank of the Brauer group of a
smooth projective variety over a p-adic local field is independent of the
prime ℓ away from the residue characteristic p.
-/
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_331481

open CategoryTheory AlgebraicGeometry

noncomputable local instance (K : Type) [Field K] (n : ℕ) :
    GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) :=
  MvPolynomial.gradedAlgebra

/-- The sheaf of units on the small étale site, written additively. -/
noncomputable def unitsSheaf (X : Scheme.{0}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{1} :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj
    ((Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ ⋙
      forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙
      CommGrpCat.toAddCommGrp ⋙ AddCommGrpCat.uliftFunctor.{1, 0})

local instance (X : Scheme.{0}) :
    IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) := by
  have : EssentiallySmall.{1} X.Etale := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}

/-- Ordinary étale cohomology in degree two with coefficients in the units. -/
noncomputable abbrev brauerCohomology (X : Scheme.{0}) : Type 1 :=
  (unitsSheaf X).H 2

/-- The subgroup of elements killed by some power of `l`. -/
def primaryPart (A : Type*) [AddCommGroup A] (l : ℕ) : AddSubgroup A :=
  ⨆ n : ℕ, AddSubgroup.torsionBy A ((l : ℤ) ^ n)

/-- The ℓ-primary part of ℚ/ℤ, an additive model for ℚℓ/ℤℓ. -/
abbrev PruferGroup (l : ℕ) := primaryPart (ℚ ⧸ (Int.castAddHom ℚ).range) l

/-- Corank `r` means a subgroup of finite index is a product of `r` Prüfer groups. -/
def HasCorank (A : Type*) [AddCommGroup A] (l r : ℕ) : Prop :=
  ∃ D : AddSubgroup (primaryPart A l),
    Finite (primaryPart A l ⧸ D) ∧ Nonempty (D ≃+ (Fin r → PruferGroup l))

/-- Projective n-space with its structural morphism to the base field. -/
noncomputable def projectiveSpaceMap (K : Type) [Field K] (n : ℕ) :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
  Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom (algebraMap K (grading 0)))

/-- A closed immersion into finite-dimensional projective space over the base. -/
def IsProjectiveOver {K : Type} [Field K] {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of K)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceMap K n = f

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
      [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K)),
      Smooth f → IsIntegral X → IsProjectiveOver f →
      ∃ r : ℕ, ∀ l : ℕ, l.Prime → l ≠ p → HasCorank (brauerCohomology X) l r := by
  sorry

end OMA.S_mo_331481
