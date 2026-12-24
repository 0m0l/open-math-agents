import Mathlib

/-!
# Limit of Green's function as metric changes (S^2 -> R^2)

Source: https://mathoverflow.net/questions/289423 (Tim Nguyen, 28 December 2017)
Credit: @sobrien032

Do the sequence of Green's operators $G_r$ (restricted to $S^2\setminus\{\textrm{north pole}\}$) converge to the usual Green's operator $G$ on $\mathbb{R}^2$ (which would be $G(x,y) = -\frac{1}{2\pi}\log(|x-y|)$ times the identity operator on $1$-forms)?

`main` states the affirmative answer, with convergence of the displayed kernels at each pair of distinct points.

Conventions:
* Use inverse stereographic coordinates scaled so that the radius `r` round metric pulls
  back to `(1 + ‖x‖² / (4*r²))⁻²` times the Euclidean metric. Thus the metric coefficients
  approach the flat ones locally smoothly as the positive real radius tends to infinity.
* A form is represented by its two coefficients in the coordinate coframe. The north chart
  uses the opposite projection and the same scale at its center. On the unit sphere the
  transition from the north chart to the south chart sends `z` to `4*z/‖z‖²`.
  `SmoothSphereForm` imposes smoothness in both charts using the covector pullback.
* `unitHodgeLaplacian` is the nonnegative Hodge Laplacian `dδ + δd` on 1-forms for this
  round metric, written in the south chart. If `w = (1 + ‖x‖²/4)²`, its first-order
  scalar expressions are `w div u` and `w curl u`. The Laplacian takes their negative
  gradient and `(∂₂(w curl u), -∂₁(w curl u))`, respectively, and adds the two.
* `IsUnitGreen` characterizes the integral kernel of the global smooth inverse on
  the unit sphere, integrated against spherical area in the second variable. Compactly
  supported smooth test forms in the south chart suffice to determine the off-diagonal
  kernel there. The compact-manifold Hodge theorem and `H¹(S²; ℝ) = 0` give invertibility.
  The Green kernel theorem for a Laplace-type operator on a closed manifold gives a kernel
  smooth off the diagonal, with a locally integrable logarithmic singularity in dimension
  two. The definition selects this kernel by classical choice. The diagonal value is set to
  zero and does not enter the limit or affect integration against area.
* `sphereGreen` transports the unit inverse to radius `r`. In the chart this is the
  homothety `x ↦ x/r` followed by constant metric rescaling by `r²`. The inverse operator
  gains `r²`, the second-variable area scales by `r²`, and the two scalar coframe changes
  cancel. The kernel relative to spherical area is therefore `K₁(x/r, y/r)`.
* The limit uses the real `atTop` filter, so only positive radii contribute. The plane
  kernel is fixed as given in the question, including its additive normalization.
  Entrywise convergence is convergence of the finite matrices at each off-diagonal pair.
  The identification and the preliminary invertibility discussion are used in the
  definitions. There are no ancillary requests in the question.
-/

namespace OMA.S_mo_289423

open Filter MeasureTheory
open scoped ContDiff Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

abbrev Kernel := Plane → Plane → Matrix (Fin 2) (Fin 2) ℝ

noncomputable def direction (i : Fin 2) : Plane :=
  EuclideanSpace.single i 1

noncomputable def partialDerivative (f : Plane → ℝ) (i : Fin 2) (x : Plane) : ℝ :=
  fderiv ℝ f x (direction i)

noncomputable def chartTransition (x : Plane) : Plane :=
  (4 / ‖x‖ ^ 2 : ℝ) • x

def SmoothSphereForm (u : Plane → Plane) : Prop :=
  ContDiff ℝ ∞ u ∧ ∃ north : Plane → Plane, ContDiff ℝ ∞ north ∧
    ∀ x : Plane, x ≠ 0 → ∀ j : Fin 2,
      north x j = ∑ i : Fin 2,
        u (chartTransition x) i * partialDerivative (fun z => chartTransition z i) j x

noncomputable def inverseUnitAreaDensity (x : Plane) : ℝ :=
  (1 + ‖x‖ ^ 2 / 4) ^ 2

noncomputable def unitHodgeLaplacian (u : Plane → Plane) (x : Plane) : Plane :=
  let ux := fun z : Plane => u z 0
  let uy := fun z : Plane => u z 1
  let div := fun z => inverseUnitAreaDensity z *
    (partialDerivative ux 0 z + partialDerivative uy 1 z)
  let curl := fun z => inverseUnitAreaDensity z *
    (partialDerivative uy 0 z - partialDerivative ux 1 z)
  WithLp.toLp 2 ![-partialDerivative div 0 x + partialDerivative curl 1 x,
                   -partialDerivative div 1 x - partialDerivative curl 0 x]

noncomputable def integrand (K : Kernel) (f : Plane → Plane)
    (x : Plane) (i : Fin 2) (y : Plane) : ℝ :=
  (∑ j : Fin 2, K x y i j * f y j) / inverseUnitAreaDensity y

noncomputable def applyUnitKernel (K : Kernel) (f : Plane → Plane) (x : Plane) : Plane :=
  WithLp.toLp 2 (fun i => ∫ y : Plane, integrand K f x i y)

def IsUnitGreen (K : Kernel) : Prop :=
  (∀ x, K x x = 0) ∧
  (∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : Plane × Plane => K p.1 p.2 i j)
    {p | p.1 ≠ p.2}) ∧
  ∀ f : Plane → Plane, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ x i, Integrable (integrand K f x i)) ∧
    SmoothSphereForm (applyUnitKernel K f) ∧ unitHodgeLaplacian (applyUnitKernel K f) = f

noncomputable def unitGreen : Kernel := Classical.epsilon IsUnitGreen

noncomputable def sphereGreen (r : ℝ) (x y : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  unitGreen (r⁻¹ • x) (r⁻¹ • y)

noncomputable def flatGreen (x y : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-(1 / (2 * Real.pi)) * Real.log ‖x - y‖ : ℝ) • 1

theorem main : ∀ x y : Plane, x ≠ y → ∀ i j : Fin 2,
    Tendsto (fun r : ℝ => sphereGreen r x y i j) atTop (𝓝 (flatGreen x y i j)) := by
  sorry

end OMA.S_mo_289423
