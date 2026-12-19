import Mathlib

namespace OMA.S_mo_103992

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

/-- Local equations of the effective Cartier divisors on one affine open. -/
def LocalEquations {P : Scheme} {r : ℕ} (D : Fin r → P.IdealSheafData)
    (U : P.affineOpens) (f : Fin r → Γ(P, U)) : Prop :=
  ∀ j, (D j).ideal U = Ideal.span {f j} ∧ IsSMulRegular Γ(P, U) (f j)

/-- The divisor ideals admit non-zero-divisor generators locally on the ambient scheme. -/
def AreEffectiveCartier {P : Scheme} {r : ℕ} (D : Fin r → P.IdealSheafData) : Prop :=
  ∀ x : P, ∃ (U : P.affineOpens) (f : Fin r → Γ(P, U)),
    x ∈ U.1 ∧ LocalEquations D U f

/-- The divisor equations form a regular sequence locally along their intersection. -/
def IsCompleteIntersection {P : Scheme} {r : ℕ} (D : Fin r → P.IdealSheafData) : Prop :=
  ∀ x : P, x ∈ (⨆ j, D j).support →
    ∃ (U : P.affineOpens) (f : Fin r → Γ(P, U)),
      x ∈ U.1 ∧ LocalEquations D U f ∧ RingTheory.Sequence.IsRegular Γ(P, U) (List.ofFn f)

/-- The canonical sequence on a chart where the divisor ideals are trivialized.
The finite product of copies of the quotient is the direct sum of the restricted
divisor ideals in these trivializations. -/
def ChartSequence {A : Type*} [CommRing A] [Algebra ℂ A] {r : ℕ}
    (I : Ideal A) (f : Fin r → A) : Prop :=
  let B := A ⧸ I
  let left : (Fin r → B) →ₗ[B] B ⊗[A] KaehlerDifferential ℂ A :=
    (Pi.basisFun B (Fin r)).constr B
      (fun j => (1 : B) ⊗ₜ[A] KaehlerDifferential.D ℂ A (f j))
  let right := KaehlerDifferential.mapBaseChange ℂ A B
  Function.Injective left ∧ Function.Exact left right ∧ Function.Surjective right

/--
MathOverflow 103992, asked by Li Zhan.
https://mathoverflow.net/questions/103992

For a complex variety P and a complete intersection V of divisors D₁ through Dᵣ,
the canonical conormal sequence for one-forms is short exact. Its left term is
the sum of the restricted divisor ideals, its middle term is the restriction
of the Kähler one-forms of P, and its right term is the Kähler one-forms of V.

In the sentence beginning Suppose P is a variety over ℂ, variety uses the
integral, separated, finite-type convention of Hartshorne, cited in the thread.
The parenthetical mention of
slight singularities allows singular ambient varieties without specifying a
singularity class. The same sentence calls V the complete intersection of the
Dⱼ, so the divisors are effective Cartier divisors and their local equations
are a regular sequence along V. The defining ideal of V is the sum of the
divisor ideals, retaining the scheme structure. The first thread comment
describes the summands using generators of the ideal. Exactness can be checked
on the affine opens trivializing the divisor ideals, where the three sheaves
correspond to the modules in ChartSequence. The displayed left arrow sends
the jth basis vector to the differential of fⱼ.

Controls checked on the transverse equations x, y and on the tangential
equations x, x + y² in affine three-space with coordinates x, y, z. The
transverse differential columns are independent. In the tangential case the
quotient is ℂ[y,z]/(y²), and the nonzero vector (−y,y) maps to zero. Both
tangential divisors are distinct and smooth. The second equation modulo x is
y², a non-zero-divisor, and their intersection has dimension one. Specializing
z to zero and computing the left map over the rationals gave rank two on a
two-dimensional domain in the transverse case and rank three on a
four-dimensional domain in the tangential case.

Not stated here: the request for references and the question about p-forms,
which are separate from the displayed short exact sequence for one-forms.
-/
theorem main : ∀ (P : Scheme) (p : P ⟶ Spec (CommRingCat.of ℂ))
    [IsIntegral P] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    (r : ℕ) (D : Fin r → P.IdealSheafData)
    (hCartier : AreEffectiveCartier D) (hCI : IsCompleteIntersection D)
    (U : P.affineOpens) (f : Fin r → Γ(P, U)) (hf : LocalEquations D U f),
    letI : Algebra ℂ Γ(P, U) :=
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appLE ⊤ U.1
        (by simp)).hom.toAlgebra
    ChartSequence ((⨆ j, D j).ideal U) f := by
  sorry

end OMA.S_mo_103992
