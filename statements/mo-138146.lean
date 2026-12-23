import Mathlib

/-!
Source: https://mathoverflow.net/questions/138146

For a coequalizer B₁ ⇉ B₂ → C of commutative A-algebras, is L_{C/A} the
coequalizer of L_{B₁/A} ⇉ L_{B₂/A}? We take the ordinary coequalizer and
compare the complexes in D(C), using derived extension of scalars to C.

The claim below gives a counterexample with A = B₂ = ℤ, B₁ = ℤ[X], and
C = ℤ/(2). The parallel arrows evaluate X at 0 and at 2. The last arrow
is the quotient map. The full cotangent complexes of this diagram over ℤ,
after extension of scalars to C, have the explicit models C[0], 0,
and ((2)/(2)²)[1] in D(C). The first two computations use the polynomial
algebra formula (https://stacks.math.columbia.edu/tag/08QH), applied also
to the polynomial algebra on zero variables. The third uses the regular
quotient formula (https://stacks.math.columbia.edu/tag/08SH) since 2 is a
non-zero-divisor in ℤ. Both maps into the zero object and the map out of
it are forced. In the cohomological indexing used by DerivedCategory,
the conormal module of the quotient sits in degree −1.
-/

namespace OMA.S_mo_138146

open CategoryTheory Limits
open scoped ZeroObject

def relationIdeal : Ideal ℤ := Ideal.span ({2} : Set ℤ)

abbrev QuotientRing := ℤ ⧸ relationIdeal

noncomputable def evalZero :
    CommAlgCat.of ℤ (Polynomial ℤ) ⟶ CommAlgCat.of ℤ ℤ :=
  CommAlgCat.ofHom (Polynomial.aeval (0 : ℤ))

noncomputable def evalTwo :
    CommAlgCat.of ℤ (Polynomial ℤ) ⟶ CommAlgCat.of ℤ ℤ :=
  CommAlgCat.ofHom (Polynomial.aeval (2 : ℤ))

def quotientMap : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ QuotientRing :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℤ relationIdeal)

noncomputable local instance : HasDerivedCategory (ModuleCat.{0} QuotientRing) :=
  HasDerivedCategory.standard _

noncomputable def sourceComplex : DerivedCategory (ModuleCat.{0} QuotientRing) :=
  (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of QuotientRing QuotientRing)

noncomputable def quotientComplex : DerivedCategory (ModuleCat.{0} QuotientRing) :=
  (DerivedCategory.singleFunctor _ (-1)).obj (ModuleCat.of QuotientRing relationIdeal.Cotangent)

/-- The ring cofork is colimiting, and its cotangent-complex cofork fails to be colimiting. -/
theorem main :
    ∃ h : evalZero ≫ quotientMap = evalTwo ≫ quotientMap,
      Nonempty (IsColimit (Cofork.ofπ quotientMap h)) ∧
      ¬ Nonempty (IsColimit (Cofork.ofπ
        (f := (0 : sourceComplex ⟶ 0)) (g := 0)
        (0 : 0 ⟶ quotientComplex) rfl)) := by
  sorry

end OMA.S_mo_138146
