import Mathlib

/-!
# Can closed forms be resolved to exact ones by a submersion?

Mattis Bakken asked this at https://mathoverflow.net/questions/460442.
Credit @evnsnclr

Every closed smooth real differential form of positive degree on a smooth manifold
has exact pullback along some surjective smooth submersion onto that manifold.
The submersion is chosen after the form, as in the last sentence of the question.

The opening sentence uses smooth manifold in the usual finite-dimensional real,
Hausdorff, second-countable, boundaryless sense. Both manifolds use this convention.
The paragraph giving degree one as an example and proceeding to degrees two and higher
sets the positive-degree convention for the final question. Pavlov's comment likewise
uses positive degrees. The theorem writes the degree as `p + 1`.
The question explicitly allows noncompact manifolds. Disconnected manifolds are
also allowed, as in Pavlov's disjoint union of coordinate balls.
https://mathoverflow.net/questions/460442#comment1194151_460442

Not stated here: the separate question about vanishing of the entire cohomology group
in degrees two and higher. The theorem states the final question about a given form.

Numerical controls used rational coordinates and centered differences on polynomial
coefficients. In degree one, 81 evaluations compared the pullback of `t dt` along
`(x,y) ↦ 2x` with `d(2x²)`. In degree two, 432 evaluations compared the pullback
of `ds ∧ dt` along `(x,y,z) ↦ (2x,3y)` with `d(6x dy)`. Nine evaluations of
the nonclosed form `x dy` gave the same derivative as `dx ∧ dy`.
-/

namespace OMA.S_mo_460442

open Manifold
open scoped Manifold ContDiff

universe u v

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M]

/-- A field of alternating covectors on the tangent spaces of a manifold. -/
abbrev Form (k : ℕ) :=
  (x : M) → ContinuousAlternatingMap ℝ (TangentSpace 𝓘(ℝ, E) x) ℝ (Fin k)

/-- Coordinate coefficients of a form, obtained by pulling back along the inverse chart. -/
noncomputable def formInChart {k : ℕ} (form : Form (E := E) (M := M) k) (x : M)
    (y : E) : ContinuousAlternatingMap ℝ E ℝ (Fin k) :=
  let chart := extChartAt 𝓘(ℝ, E) x
  (form (chart.symm y)).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) chart.symm chart.target y)

/-- A form is smooth when its coordinate coefficients are smooth on each chart image. -/
def SmoothForm {k : ℕ} (form : Form (E := E) (M := M) k) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (formInChart form x) (extChartAt 𝓘(ℝ, E) x).target

/-- Take the exterior derivative in coordinates and transport it to the tangent space. -/
noncomputable def exteriorDerivative {k : ℕ} (form : Form (E := E) (M := M) k) :
    Form (E := E) (M := M) (k + 1) :=
  fun x =>
    let chart := extChartAt 𝓘(ℝ, E) x
    (extDerivWithin (formInChart form x) chart.target (chart x)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) chart x)

/-- Pull back an alternating covector by the tangent map at each point. -/
noncomputable def pullback
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type v} [TopologicalSpace N] [ChartedSpace F N]
    {k : ℕ} (f : N → M) (form : Form (E := E) (M := M) k) :
    Form (E := F) (M := N) k :=
  fun x => (form (f x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) f x)

end Forms

theorem main :
    ∀ (m p : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ M]
      (form : Form (E := EuclideanSpace ℝ (Fin m)) (M := M) (p + 1)),
    SmoothForm form → (∀ x, exteriorDerivative form x = 0) →
    ∃ (n : ℕ) (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : SecondCountableTopology N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ N)
      (f : N → M),
      Function.Surjective f ∧
      IsSubmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ f ∧
      ∃ η : Form (E := EuclideanSpace ℝ (Fin n)) (M := N) p,
        SmoothForm η ∧ pullback f form = exteriorDerivative η := by
  sorry

end OMA.S_mo_460442
