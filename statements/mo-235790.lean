import Mathlib.Algebra.Module.SpanRank
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.Tactic.NormNum

/-!
# Generators of the integral model of a finite map of an affine curve

The coordinate rings over the rational and complex numbers are obtained by base
change from the integral coordinate ring. The polynomial variable on the target
acts by the given nonconstant regular function. Degree means the degree of the
extension of function fields. The integral pushforward is a sheaf on the
arithmetic affine line.
-/

noncomputable section

namespace OMA.S_mo_235790

open CategoryTheory AlgebraicGeometry Module Opposite TopologicalSpace
open scoped TensorProduct

abbrev ZLine := Polynomial ℤ
abbrev QLine := Polynomial ℚ
abbrev CLine := Polynomial ℂ

scoped instance polynomialAlgebra (T : Type) [Field T] :
    Algebra ZLine (Polynomial T) :=
  (Polynomial.mapRingHom (Int.castRingHom T)).toAlgebra

abbrev QModel (B : Type) [CommRing B] [Algebra ZLine B] := QLine ⊗[ZLine] B
abbrev CModel (B : Type) [CommRing B] [Algebra ZLine B] := CLine ⊗[ZLine] B

/-- The number of generators of the entire finite module. -/
noncomputable def generators (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : ℕ :=
  (⊤ : Submodule R M).spanFinrank

noncomputable def degree (R S : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [FaithfulSMul R S] : ℕ :=
  letI := FractionRing.liftAlgebra (R := R) (K := FractionRing S)
  Module.finrank (FractionRing R) (FractionRing S)

/-- The direct image of the structure sheaf along the morphism induced by the algebra map. -/
noncomputable def directImage (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    (Spec (CommRingCat.of R)).Modules :=
  (Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj
    (SheafOfModules.unit (Spec (CommRingCat.of S)).ringCatSheaf)

/-- The direct image is a trivial vector bundle of the indicated rank. -/
def TrivialImage (R S : Type) [CommRing R] [CommRing S] [Algebra R S] (d : ℕ) : Prop :=
  Nonempty (directImage R S ≅ SheafOfModules.free (Fin d))

/-- A compatible section of an affine sheaf evaluated on the whole spectrum. -/
abbrev globalValue {R : CommRingCat.{0}} {M : (Spec R).Modules} (s : M.sections) :
    (moduleSpecΓFunctor (R := R)).obj M :=
  s.val (.op ⊤)

/-- The cardinalities of finite families of global sections generating the sheaf. -/
def sectionCounts {R : CommRingCat.{0}} (M : (Spec R).Modules) : Set ℕ :=
  {n | ∃ s : Fin n → M.sections, Epi (M.freeHomEquiv.symm s)}

/-- The ranks of finite free sheaves admitting a surjection onto the sheaf. -/
def freeRanks {R : CommRingCat.{0}} (M : (Spec R).Modules) : Set ℕ :=
  {n | ∃ p : SheafOfModules.free (Fin n) ⟶ M, Epi p}

/-- The spanning criterion for every finite family and both descriptions of its minimum size. -/
def GenerationDescription (R : CommRingCat.{0}) (M : (Spec R).Modules) (d : ℕ) : Prop :=
  (∀ (n : ℕ) (s : Fin n → M.sections), Epi (M.freeHomEquiv.symm s) ↔
    Submodule.span R (Set.range fun i => globalValue (R := R) (M := M) (s i)) = ⊤) ∧
  IsLeast (sectionCounts (R := R) M) d ∧ IsLeast (freeRanks (R := R) M) d

abbrev VerticalPoint := ZMod 2

scoped instance verticalPointAlgebra : Algebra ZLine VerticalPoint :=
  (Polynomial.eval₂RingHom (Int.castRingHom VerticalPoint) 0).toAlgebra

/-- The algebra with presentation `ℤ[t,e]/(e²-e, 2e, te)`, namely the affine line
and one additional point over `(2,t)`. The target coordinate acts by `(t,0)`. -/
abbrev VerticalModel := ZLine × VerticalPoint

/-- For the integral pushforward, a finite family generates the sheaf exactly when
its values on the entire arithmetic line span the module of sections. The algebraic
generator number is both the smallest size of such a family and the smallest rank
of a free sheaf surjecting onto the pushforward. Strict inequality detects the lack
of a global frame of the generic rank. The complex pushforward has a global frame
indexed by the degree, and the last clauses exhibit two integral models with the
same rational and complex morphisms but different generator numbers. -/
theorem main :
    (∀ (B : Type) [CommRing B] [Algebra ZLine B] [Module.Finite ZLine B]
      [IsDomain (QModel B)] [FaithfulSMul QLine (QModel B)]
      [IsDomain (CModel B)] [FaithfulSMul CLine (CModel B)],
      generators QLine (QModel B) = Module.finrank QLine (QModel B) ∧
      (generators QLine (QModel B) < generators ZLine B ↔
        ¬ TrivialImage ZLine B (generators QLine (QModel B))) ∧
      TrivialImage CLine (CModel B) (degree CLine (CModel B)) ∧
      generators QLine (QModel B) = degree CLine (CModel B) ∧
      GenerationDescription (CommRingCat.of ZLine) (directImage ZLine B) (generators ZLine B)) ∧
    generators ZLine ZLine = 1 ∧ 1 < generators ZLine VerticalModel ∧
    Nonempty (QModel VerticalModel ≃ₐ[QLine] QModel ZLine) ∧
    Nonempty (CModel VerticalModel ≃ₐ[CLine] CModel ZLine) := by
  sorry

end OMA.S_mo_235790
