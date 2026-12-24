import Mathlib

/-!
# MathOverflow 321341: Normality of blow-ups of higher-dimensional rational singularities

Source: https://mathoverflow.net/questions/321341

Lipman (1969, Theorem 8.1) proved that the blow-up of a rational singularity on a normal surface
is still normal. MathOverflow 321341 asks: let `X` be a normal variety with only rational
singularities and `Z` an irreducible subvariety of `X` of codimension `≥ 3`; is the blow-up
`Bl_Z X` necessarily normal?

Formalization notes:
- We formalize the question in the affirmative for normal affine varieties `X = Spec R` over `ℂ`
  (where `R` is an integrally closed finite-type `ℂ`-algebra domain) with rational singularities
  and irreducible closed subvarieties `Z = V(I)` of codimension `≥ 3` (`I` prime of height `≥ 3`).
  Restricting to normal affine varieties over `ℂ` strengthens a disproof.
- Rational singularities are formalized via the standard definition: existence of a proper
  birational morphism `π : Y ⟶ Spec R` from a smooth `ℂ`-scheme `Y` such that
  `π.app ⊤ : Γ(Spec R, ⊤) ⟶ Γ(Y, ⊤)` is bijective and the ordered Čech cohomology
  `Ȟ^{q+1}(U, 𝒪_Y)` vanishes for all `q ≥ 0` on a finite affine open cover `U` of `Y` (which
  computes `H^{q+1}(Y, 𝒪_Y) = R^{q+1} π_* 𝒪_Y` since `Y` is separated over `Spec R`).
- For an integral affine scheme `X = Spec R` and a nonzero ideal `I`, the blow-up `Bl_{V(I)} X`
  is covered by the standard affine charts `Spec (R[I / f])` (`0 ≠ f ∈ I`), so `Bl_{V(I)} X` is
  normal if and only if each affine blow-up chart `R[I / f]` is integrally closed.
-/

namespace OMA.S_mo_321341

open AlgebraicGeometry CategoryTheory

/-- The intersection `U_{σ 0} ∩ ⋯ ∩ U_{σ q}` for a strictly increasing index tuple `σ`. -/
def cechOpen {Y : Scheme.{0}} {m q : ℕ} (U : Fin m → Y.Opens)
    (σ : Fin (q + 1) ↪o Fin m) : Y.Opens :=
  ⨅ k : Fin (q + 1), U (σ k)

/-- Ordered Čech `q`-cochains of the structure sheaf `𝒪_Y` on a finite open cover `U`. -/
abbrev CechCochain {Y : Scheme.{0}} {m : ℕ} (U : Fin m → Y.Opens) (q : ℕ) : Type :=
  ∀ σ : Fin (q + 1) ↪o Fin m, Γ(Y, cechOpen U σ)

/-- The ordered Čech coboundary `d^q : Ȟ^q → Ȟ^{q+1}` of `𝒪_Y` on `U`. -/
noncomputable def cechDiff {Y : Scheme.{0}} {m : ℕ} (U : Fin m → Y.Opens) (q : ℕ)
    (c : CechCochain U q) : CechCochain U (q + 1) :=
  fun τ =>
    ∑ r : Fin (q + 2),
      ((-1 : ℤ) ^ (r : ℕ)) •
        (Y.presheaf.map
          (homOfLE (le_iInf fun k => iInf_le (fun j => U (τ j)) (r.succAbove k))).op).hom
          (c ((Fin.succAboveOrderEmb r).trans τ))

/-- Vanishing of the `(q + 1)`-th ordered Čech cohomology group `Ȟ^{q+1}(U, 𝒪_Y) = 0`. -/
def CechVanishes {Y : Scheme.{0}} {m : ℕ} (U : Fin m → Y.Opens) (q : ℕ) : Prop :=
  ∀ c : CechCochain U (q + 1), cechDiff U (q + 1) c = 0 →
    ∃ b : CechCochain U q, cechDiff U q b = c

/-- `Spec R` has rational singularities over `ℂ`: it admits a proper birational morphism
`π : Y ⟶ Spec R` from a smooth `ℂ`-scheme `Y` with `π_* 𝒪_Y ≅ 𝒪_{Spec R}` and
`H^{q+1}(Y, 𝒪_Y) = 0` for all `q ≥ 0` (computed by Čech cohomology on a finite affine open cover
of the separated scheme `Y`). -/
def HasRationalSingularities (R : Type) [CommRing R] [Algebra ℂ R] : Prop :=
  ∃ (Y : Scheme.{0}) (π : Y ⟶ Spec (CommRingCat.of R)),
    Smooth (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) ∧
    IsProper π ∧
    Scheme.BirationalOver π (𝟙 (Spec (CommRingCat.of R))) ∧
    Function.Bijective (π.app ⊤).hom ∧
    ∃ (m : ℕ) (U : Fin m → Y.Opens),
      (∀ i, IsAffineOpen (U i)) ∧
      (⨆ i, U i = ⊤) ∧
      ∀ q : ℕ, CechVanishes U q

/-- The standard affine blow-up chart `R[I / f] ⊆ Frac(R)` of `Bl_{V(I)}(Spec R)` for `f ∈ I`. -/
noncomputable def blowupChart (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (f : R) :
    Subalgebra R (FractionRing R) :=
  Algebra.adjoin R {q : FractionRing R |
    ∃ a ∈ I, q = algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) f}

/-- Normality of the blow-up `Bl_{V(I)}(Spec R)`: every standard affine chart `R[I / f]`
(`0 ≠ f ∈ I`) is integrally closed. -/
def BlowUpIsNormal (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) : Prop :=
  ∀ f ∈ I, f ≠ 0 → IsIntegrallyClosed (blowupChart R I f)

/-- MathOverflow 321341: for every normal affine `ℂ`-variety `X = Spec R` with rational
singularities and every irreducible closed subvariety `Z = V(I)` of codimension `≥ 3`,
the blow-up `Bl_Z X` is normal. -/
theorem main :
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
      [IsDomain R] [IsIntegrallyClosed R],
      HasRationalSingularities R →
      ∀ (I : Ideal R), I.IsPrime → (3 : ℕ∞) ≤ I.height →
        BlowUpIsNormal R I := by
  sorry

end OMA.S_mo_321341
