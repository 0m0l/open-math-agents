import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Stokes' formula on rough oriented surfaces

Source: YuerWu, MathOverflow 406879, "Can we define surface integral
on 'bad surface'?"
https://mathoverflow.net/questions/406879/can-we-define-surface-integral-on-bad-surface

Use the finite-mass current model in three dimensions. A surface is
represented by its oriented area measure N dμ. For a rectifiable surface
one can take Hausdorff area with multiplicity and the measurable oriented
unit normal. Its flux on a vector field G is the integral of N dot G.
Only the measure and density enter, with no smoothness condition on the
surface. Likewise B dν represents the oriented boundary. Background:
Alberti and Marchese, "On the differentiability of Lipschitz functions
with respect to measures in the Euclidean space", p. 32, on currents,
boundary and mass. https://cvgmt.sns.it/media/doc/paper/2500/gam-differentiability-v7.4.pdf

In general the distributional boundary acts on F by flux against curl F.
When does this give an actual boundary integral? We prove a criterion for
every proposed reference measure ν and every bound C. No boundary density
is assumed in the estimate on the left. The same C works in both directions.
For a finite-mass boundary one may choose its total variation as reference
measure, so its unit orientation is square integrable. A bare set supplies
neither orientation nor the required boundary control.

Test fields are C¹. We write out the L² traces to cover noncompact surfaces
as well: f and g are the almost everywhere classes of F and curl F for
the respective measures. All displayed integrals exist by Cauchy–Schwarz.
The criterion uses the ordinary curl, in cyclic coordinates modulo three.
-/

-- Credit: @fallen-blossom

open MeasureTheory
open scoped RealInnerProductSpace

namespace OMA.S_mo_406879

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def rot (F : Space → Space) (x : Space) : Space :=
  WithLp.toLp 2 fun i : Fin 3 =>
    fderiv ℝ F x (EuclideanSpace.single (i + 1) 1) (i + 2) -
    fderiv ℝ F x (EuclideanSpace.single (i + 2) 1) (i + 1)

def Traces [MeasurableSpace Space] (μ ν : Measure Space) (f : Lp Space 2 ν) (g : Lp Space 2 μ) : Prop :=
  ∃ F : Space → Space, ContDiff ℝ 1 F ∧
    (∀ᵐ x ∂ν, f x = F x) ∧ (∀ᵐ x ∂μ, g x = rot F x)

theorem main :
    ∀ [MeasurableSpace Space] (μ ν : Measure Space) (N : Lp Space 2 μ) (C : ℝ), 0 ≤ C →
      ((∀ f g, Traces μ ν f g →
          |∫ x, ⟪N x, g x⟫ ∂μ| ≤ C * ‖f‖) ↔
        ∃ B : Lp Space 2 ν, ‖B‖ ≤ C ∧
          ∀ f g, Traces μ ν f g →
            (∫ x, ⟪N x, g x⟫ ∂μ) = ∫ x, ⟪B x, f x⟫ ∂ν) := by
  sorry

end OMA.S_mo_406879

