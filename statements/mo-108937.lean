import Mathlib.Algebra.DirectSum.Idempotents
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Ideal.Quotient.Index
import Mathlib.RingTheory.SimpleModule.Isotypic

/-!
# Writing a basis of a representation for `GL₂(ℚₚ)` in terms of the new vector

Source: https://mathoverflow.net/questions/108937

The field is a characteristic-zero fraction field of a complete discrete valuation ring
with finite residue field. The kernel of reduction on `GL₂(𝒪)` modulo `𝔭^m` is the
principal congruence subgroup. At level zero this is the whole of `GL₂(𝒪)`. Smoothness
uses these subgroups as a neighborhood basis of the identity. The central character and
least conductor level are inputs. The Whittaker functional is equivariant for the given
nontrivial additive character of open kernel, and its value on the new vector is one.
At conductor zero the new-vector condition is spherical invariance.

At every level, form a family by translating the new vector, averaging each translate
over the image of the principal congruence subgroup in a finite quotient that acts on
the translate, and applying the individual isotypic idempotents of the level quotient.
These idempotents are the coordinates of the identity in the isotypic decomposition
of the finite group algebra. Well-order the candidates and keep a candidate when it is
outside the span of the preceding candidates. The retained vectors form a basis, with
each vector in the indicated isotypic component.
-/

namespace OMA.S_mo_108937

open scoped MonoidAlgebra

abbrev GL₂ (R : Type*) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R

section LocalField

variable (O : Type*) [CommRing O] [IsLocalRing O]

abbrev integralMap (F : Type*) [Field F] [Algebra O F] : GL₂ O →* GL₂ F :=
  Matrix.GeneralLinearGroup.map (algebraMap O F)

abbrev reduction (m : ℕ) : GL₂ O →* GL₂ (O ⧸ IsLocalRing.maximalIdeal O ^ m) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ m))

abbrev congruence (m : ℕ) : Subgroup (GL₂ O) := (reduction O m).ker

abbrev LevelQuotient (m : ℕ) := GL₂ O ⧸ congruence O m

instance [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)] (m : ℕ) :
    Finite (LevelQuotient O m) := by
  let : Finite (O ⧸ IsLocalRing.maximalIdeal O ^ m) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian (IsLocalRing.maximalIdeal O)) m
  let : Finite (GL₂ (O ⧸ IsLocalRing.maximalIdeal O ^ m)) :=
    Finite.of_injective _ Units.val_injective
  exact Finite.of_injective _ (QuotientGroup.kerLift_injective (reduction O m))

end LocalField

section Representation

variable (O : Type*) [CommRing O] [IsLocalRing O]
variable {F : Type*} [Field F] [Algebra O F]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable abbrev fixedAt (ρ : Representation ℂ (GL₂ F) V) (m : ℕ) : Submodule ℂ V :=
  Representation.invariants ((ρ.comp (integralMap O F)).comp (congruence O m).subtype)

noncomputable abbrev quotientAction (ρ : Representation ℂ (GL₂ F) V) (m : ℕ) :
    Representation ℂ (LevelQuotient O m) (fixedAt O ρ m) :=
  Representation.quotientToInvariants (ρ.comp (integralMap O F)) (congruence O m)

variable {O} in
def unipotent (t : F) : GL₂ F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp [Matrix.det_fin_two])

def newLevelCondition (ρ : Representation ℂ (GL₂ F) V) (ω : Fˣ →* ℂˣ)
    (n : ℕ) (v : V) : Prop :=
  if n = 0 then v ∈ fixedAt O ρ 0 else
    ∀ k : GL₂ O, k 1 0 ∈ IsLocalRing.maximalIdeal O ^ n →
      ∃ a : Fˣ, (a : F) = algebraMap O F (k 0 0) ∧
        ρ (integralMap O F k) v = (ω a : ℂ) • v

abbrev averagingGroup (m l : ℕ) :=
  (congruence O m).map (QuotientGroup.mk' (congruence O l))

/-- The average on the fixed space at level `l`, over the image of the level-`m` subgroup. -/
noncomputable def finiteAverage [IsNoetherianRing O]
    [Finite (O ⧸ IsLocalRing.maximalIdeal O)]
    (ρ : Representation ℂ (GL₂ F) V) (m l : ℕ) : fixedAt O ρ l →ₗ[ℂ] fixedAt O ρ l := by
  letI := Fintype.ofFinite (averagingGroup O m l)
  letI : Invertible (Fintype.card (averagingGroup O m l) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  exact Representation.averageMap ((quotientAction O ρ l).comp (averagingGroup O m l).subtype)

/-- The isotypic direct sum decomposition of the regular module of a finite group. -/
noncomputable abbrev regularDecomposition {Q : Type*} [Group Q] [Finite Q]
    [DecidableEq (isotypicComponents ℂ[Q] ℂ[Q])] :
    DirectSum.Decomposition (fun c : isotypicComponents ℂ[Q] ℂ[Q] => (c.val : Ideal ℂ[Q])) := by
  letI : NeZero (Nat.card Q : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := Q)).ne'⟩
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents ℂ[Q] ℂ[Q]))
    ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents ℂ[Q] ℂ[Q]))).chooseDecomposition

/-- The component of the identity in the indicated isotypic component of the regular module. -/
noncomputable def regularIdempotent {Q : Type*} [Group Q] [Finite Q]
    (c : isotypicComponents ℂ[Q] ℂ[Q]) : ℂ[Q] := by
  classical
  letI := regularDecomposition (Q := Q)
  exact DirectSum.idempotent Subtype.val c

/-- A vector in the averaging family, with its corresponding quotient isotypic component. -/
def BasisCandidate [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)]
    (ρ : Representation ℂ (GL₂ F) V) (v₀ : V) (m : ℕ)
    (x : (quotientAction O ρ m).asModule) : Prop :=
  ∃ (g : GL₂ F) (l : ℕ) (hg : ρ g v₀ ∈ fixedAt O ρ l)
    (a : isotypicComponents (ℂ[LevelQuotient O m]) (ℂ[LevelQuotient O m]))
    (y : fixedAt O ρ m),
    (y : V) = (finiteAverage O ρ m l ⟨ρ g v₀, hg⟩ : V) ∧
    x = regularIdempotent a • (quotientAction O ρ m).asModuleEquiv.symm y ∧
    ∃ S : Submodule (ℂ[LevelQuotient O m]) (ℂ[LevelQuotient O m]),
      IsSimpleModule (ℂ[LevelQuotient O m]) S ∧
      a.val = isotypicComponent (ℂ[LevelQuotient O m]) (ℂ[LevelQuotient O m]) S ∧
      x ∈ isotypicComponent (ℂ[LevelQuotient O m]) (quotientAction O ρ m).asModule S

end Representation

/-- The vectors retained by the span test in the given ordering. -/
def greedySet {W : Type*} [AddCommGroup W] [Module ℂ W]
    (r : W → W → Prop) (s : Set W) : Set W :=
  {x | x ∈ s ∧ x ∉ Submodule.span ℂ {y | y ∈ s ∧ r y x}}

theorem main :
    ∀ (O : Type*) [CommRing O] [IsDomain O] (hDVR : IsDiscreteValuationRing O),
      letI := hDVR
      ∀ [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)]
      (F : Type*) [Field F] [CharZero F] [Algebra O F] [IsFractionRing O F]
      (V : Type*) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GL₂ F) V) (ω : Fˣ →* ℂˣ)
      (ψ : AddChar F ℂ) (Λ : V →ₗ[ℂ] ℂ) (n : ℕ) (v₀ : V),
      ρ.IsIrreducible →
      (∀ v : V, ∃ l : ℕ, v ∈ fixedAt O ρ l) →
      (∀ (a : Fˣ) (v : V), ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) a) v = (ω a : ℂ) • v) →
      (∃ j : ℕ, ∀ x : O, x ∈ IsLocalRing.maximalIdeal O ^ j → ψ (algebraMap O F x) = 1) →
      ψ ≠ 1 →
      (∀ (t : F) (v : V), Λ (ρ (unipotent t) v) = ψ t * Λ v) →
      IsLeast {j : ℕ | ∃ v : V, v ≠ 0 ∧ newLevelCondition O ρ ω j v} n →
      newLevelCondition O ρ ω n v₀ → Λ v₀ = 1 →
      ∀ m : ℕ,
        let W := (quotientAction O ρ m).asModule
        let candidates : Set W := {x | BasisCandidate O ρ v₀ m x}
        ∃ (r : W → W → Prop) (_ : IsWellOrder W r)
          (b : Module.Basis (greedySet r candidates) ℂ W), ∀ i, b i = i.val := by sorry

end OMA.S_mo_108937
