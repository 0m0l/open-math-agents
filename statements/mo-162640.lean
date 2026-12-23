import Mathlib

/-!
# Special elements of the bidual of a group algebra

Source: https://mathoverflow.net/questions/162640

Let `G` be a locally compact Hausdorff group with left Haar measure. For
`n ∈ L¹(G)**` and `f ∈ L¹(G)* = L∞(G)`, the source asks which `n` have
`x ↦ ⟨δ_x · n, f⟩` in `C₀(G)` for every `f`. Left convolution by `δ_x`
on `L¹(G)` is the translation `u(y) ↦ u(x⁻¹ y)`; taking its adjoint
gives `f · δ_x`, so the coefficient is `n(f · δ_x)`.

The characterization is that these `n` are precisely evaluation at
the identity of bounded complex-linear intertwiners from `L¹(G)*`
to `C₀(G)`. The covariance of such an intertwiner `T` is
`T(f · δ_g)(x) = T(f)(gx)`. The intertwiner is unique and has norm
`‖n‖`. Also, every nonzero such `n` has compact stabilizer.
-/

open Filter MeasureTheory
open scoped ZeroAtInfty

namespace OMA.S_mo_162640

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- The complex group algebra as a normed space with respect to left Haar measure. -/
noncomputable abbrev GroupL1 (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G]
    [BorelSpace G] :=
  Lp ℂ 1 (Measure.haar : Measure G)

/-- Left convolution by a Dirac mass. -/
noncomputable def translate (g : G) : GroupL1 G →L[ℂ] GroupL1 G :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun y : G => g⁻¹ * y)
    (measurePreserving_mul_left Measure.haar g⁻¹)).toContinuousLinearMap

/-- The adjoint of left convolution by a Dirac mass. -/
noncomputable def dualTranslate (g : G) (f : StrongDual ℂ (GroupL1 G)) :
    StrongDual ℂ (GroupL1 G) :=
  f.comp (translate g)

/-- The coefficient obtained by translating a bidual element and then pairing with the dual. -/
noncomputable def coefficient (n : StrongDual ℂ (StrongDual ℂ (GroupL1 G)))
    (f : StrongDual ℂ (GroupL1 G)) (g : G) : ℂ :=
  n (dualTranslate g f)

/-- The condition in the question, with the cocompact filter expressing vanishing at infinity. -/
def HasC0Coefficients (n : StrongDual ℂ (StrongDual ℂ (GroupL1 G))) : Prop :=
  ∀ f, Continuous (coefficient n f) ∧ Tendsto (coefficient n f) (cocompact G) (nhds 0)

/-- Evaluation at the identity of a translation-equivariant operator gives the requested element. -/
def Represents (n : StrongDual ℂ (StrongDual ℂ (GroupL1 G)))
    (T : StrongDual ℂ (GroupL1 G) →L[ℂ] C₀(G, ℂ)) : Prop :=
  (∀ f, T f 1 = n f) ∧ (∀ (f : StrongDual ℂ (GroupL1 G)) (g x : G),
    T (dualTranslate g f) x = T f (g * x))

theorem main :
    ∀ n : StrongDual ℂ (StrongDual ℂ (GroupL1 G)),
    (HasC0Coefficients n ↔ ∃! T, Represents n T) ∧
    (∀ T, Represents n T → ‖T‖ = ‖n‖) ∧
    (HasC0Coefficients n → n ≠ 0 →
      IsCompact {g : G | ∀ f, coefficient n f g = n f}) := by
  sorry

end OMA.S_mo_162640
