import Mathlib

namespace OMA.S_mo_130339

open CategoryTheory AlgebraicGeometry

universe u

noncomputable abbrev padicBase (p : ℕ) [Fact p.Prime] : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℤ_[p]))

/-- The algebra on sections induced by the structural morphism. -/
noncomputable abbrev sectionsAlgebra {p : ℕ} [Fact p.Prime] {X : Scheme.{u}}
    (f : X ⟶ padicBase.{u} p) (U : X.Opens) :
    Algebra (ULift.{u} ℤ_[p]) Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{u} ℤ_[p]))).inv ≫
    f.appLE ⊤ U (by simp)).hom.toAlgebra

/--
Nicolás, Hodge filtration over the p-adic integers.
https://mathoverflow.net/questions/130339

For every prime p and every smooth proper scheme over the p-adic integers,
the inclusion of the de Rham complex starting in form degree one induces an
injection on degree-one hypercohomology. This is the case i = j = 1 of the
question. It is stated in the equivalent form that every global regular
function has zero relative differential.

The prime and the smooth proper morphism are those in the first two sentences
of the question. The notation Ω^{•≥j} denotes truncation by form degree. For
j = 1 the quotient of the full de Rham complex by this truncation is the
structure sheaf in degree zero. The connecting map sends a global function to
its differential, viewed as a closed global one-form in degree-one truncated
hypercohomology. That differential vanishes exactly when it vanishes on every
affine open, where `KaehlerDifferential.D` computes the relative differential.
The universe lift is canonically isomorphic to the p-adic integers.

Not stated here: the general range of i and j, which calls for relative de
Rham hypercohomology beyond this degree-one kernel description.

As a control, for p = 2 and 3 modulo p², degree-at-most-two polynomials on the
two standard charts of the projective line were enumerated and matched by
their Laurent coefficients on the overlap. There were 4 and 9 matching pairs,
respectively, all constant with zero differential. The affine-line coordinate
had derivative coefficient 1 over each of the same rings.

The stated degree is also covered by Li and Liu, Theorem 4.18(3), after
completion over the p-adic integers.
https://arxiv.org/pdf/2204.03411#page=29
-/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (X : Scheme.{u})
      (f : X ⟶ padicBase.{u} p) [Smooth f] [IsProper f]
      (a : Γ(X, ⊤)) (U : X.Opens), IsAffineOpen U →
      letI := sectionsAlgebra f U
      KaehlerDifferential.D (ULift.{u} ℤ_[p]) Γ(X, U)
        ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) a) = 0 := by
  sorry

end OMA.S_mo_130339
