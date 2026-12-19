import Mathlib

/-!
Source: https://mathoverflow.net/questions/211858

The post asks about a chain homotopy comparison suggested by notes on
derived functors, how acyclic resolutions compute derived functors, and
whether the computation can avoid dimension shifting. This
formalization answers only the chain homotopy question on the
right-derived side. The quasi-isomorphism comparison, the computation
of derived functors, and the question about dimension shifting are
outside the scope of the formalization.

Here the proposed comparison is between the images under an additive
left exact functor of the augmented acyclic resolution and of some
augmented injective resolution. A resolution is a quasi-isomorphism
from the object in degree zero to the unaugmented complex. Acyclicity
means that every positive right derived functor vanishes on each term.

The proposed comparison is false even with the existential choice of
injective resolution. For the identity functor on abelian groups, take
the integers resolved by themselves in degree zero. A homotopy
equivalence with an augmented injective resolution would make the
integers a retract of an injective group, contradicting their
noninjectivity.

Greg Stevenson points out the identity-functor obstruction in a
MathOverflow comment using the zero object. Simon Wadsley's answer
refers to the acyclic-resolution theorem for the cohomology comparison.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_211858

open CategoryTheory CategoryTheory.Limits

noncomputable section

structure AcyclicResolution {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions C]
    (F : C ⥤ D) [F.Additive] (X : C) where
  complex : CochainComplex C ℕ
  ι : (CochainComplex.single₀ C).obj X ⟶ complex
  exactness : QuasiIso ι
  acyclic (j k : ℕ) : IsZero ((F.rightDerived (k + 1)).obj (complex.X j))

def Augmented {C : Type*} [Category C] [Abelian C] {X : C} {R : CochainComplex C ℕ}
    (ι : (CochainComplex.single₀ C).obj X ⟶ R) : CochainComplex C ℕ :=
  R.augment (CochainComplex.fromSingle₀Equiv R X ι).1
    (CochainComplex.fromSingle₀Equiv R X ι).2

theorem main :
    ∀ (C D : Type 1) [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
      [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
      (X : C) (R : AcyclicResolution F X), ∃ I : InjectiveResolution X,
        Nonempty (HomotopyEquiv
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (Augmented R.ι))
          ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (Augmented I.ι))) := by
  sorry

end

end OMA.S_mo_211858
