import OMAStatements.S_mo_224509
import Mathlib

-- Credit: @bigdegenenergy

open AlgebraicGeometry CategoryTheory

namespace OMA.R_mo_224509_R1

/-- Equivariantization with a supplied immersion into a proper ambient scheme.
The intended construction takes the scheme-theoretic image of the orbit map into
 the finite fiber power of the ambient scheme. The projection at the identity
recovers the given immersion. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G]
    (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX]
    (ρ : G →* Aut X), (∀ g : G, (ρ g).hom ≫ sX = sX) →
    ∀ (P : Scheme.{0}) (sP : P ⟶ Spec (.of ℂ)) [IsProper sP]
      (i : X ⟶ P) [IsImmersion i], i ≫ sP = sX →
    ∃ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) (ρY : G →* Aut Y) (j : X ⟶ Y),
      IsIntegral Y ∧ IsProper sY ∧ (∀ g : G, (ρY g).hom ≫ sY = sY) ∧
      IsOpenImmersion j ∧ Dense (Set.range j.base) ∧ j ≫ sY = sX ∧
      ∀ g : G, (ρ g).hom ≫ j = j ≫ (ρY g).hom

/-- Ordinary compactification on the complement of the case with a graded
`Proj` presentation of a projective ambient. The degree-zero ring is identified
with the base by the displayed isomorphism. No action is involved. -/
def H2 : Prop :=
  ∀ (X : Scheme.{0}) (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X]
    [LocallyOfFiniteType sX] [QuasiCompact sX] [IsSeparated sX],
    (¬ ∃ (P : Scheme.{0}) (sP : P ⟶ Spec (.of ℂ)) (i : X ⟶ P),
      IsImmersion i ∧ i ≫ sP = sX ∧
      ∃ (A : Type) (_ : CommRing A) (𝒜 : ℕ → AddSubgroup A) (_ : GradedRing 𝒜)
        (_ : Algebra.FiniteType (𝒜 0) A)
        (e : Spec (.of (𝒜 0)) ≅ Spec (.of ℂ)) (p : P ≅ Proj 𝒜),
        p.hom ≫ Proj.toSpecZero 𝒜 ≫ e.hom = sP) →
    ∃ (P : Scheme.{0}) (sP : P ⟶ Spec (.of ℂ)) (i : X ⟶ P),
      IsProper sP ∧ IsOpenImmersion i ∧ i ≫ sP = sX

theorem main : H1 → H2 → type_of% @OMA.S_mo_224509.main := by
  classical
  intro h1 h2 G _ _ X sX _ _ _ _ ρ hρ
  by_cases hp : ∃ (P : Scheme.{0}) (sP : P ⟶ Spec (.of ℂ)) (i : X ⟶ P),
      IsImmersion i ∧ i ≫ sP = sX ∧
      ∃ (A : Type) (_ : CommRing A) (𝒜 : ℕ → AddSubgroup A) (_ : GradedRing 𝒜)
        (_ : Algebra.FiniteType (𝒜 0) A)
        (e : Spec (.of (𝒜 0)) ≅ Spec (.of ℂ)) (p : P ≅ Proj 𝒜),
        p.hom ≫ Proj.toSpecZero 𝒜 ≫ e.hom = sP
  · obtain ⟨P, sP, i, hi, heq, A, hA, 𝒜, hgr, hft, e, p, rfl⟩ := hp
    haveI : IsProper (p.hom ≫ Proj.toSpecZero 𝒜 ≫ e.hom) := inferInstance
    exact h1 G X sX ρ hρ P _ i heq
  · obtain ⟨P, sP, i, hP, hi, heq⟩ := h2 X sX hp
    exact h1 G X sX ρ hρ P sP i heq

end OMA.R_mo_224509_R1
