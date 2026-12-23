import Mathlib

/-!
# The square-integrability of $p$ and $\nabla u$

Source: https://mathoverflow.net/questions/414667 (Samiha  Belmor, 25 January 2022)
Credit: @sobrien032

Question: “When $n=2$, I am confused a little bit. I am trying to prove the
square-integrability of $p$, and $\nabla u$ when $f \in W^{1,1}(\Bbb R^2)$,
and to do this I thought about the Hardy–Littlewood–Sobolev inequality but
that somehow couldn't help:
I would be so grateful if you share any thoughts.”

`main` states that the whole-plane Stokes pressure and every entry of the
velocity gradient are in Lebesgue \(L^2\) for every \(W^{1,1}\) force.

* `Plane` uses Cartesian coordinates with product Lebesgue measure. The force has
  two real components. `radiusSq` is the squared Euclidean length.
* `InW11` requires each force component and both of its first weak partials
  to be integrable. `HasWeakPartial` tests the integration-by-parts identity
  against all smooth compactly supported scalar functions.
* The divergence in the convolution denotes contraction with the force
  components. `pressure` is \(-\sum_j \partial_j\Gamma * f_j\) for
  \(\Gamma=-\log|x|/(2\pi)\). This fixes the pressure given by the displayed
  fundamental solution.
* `velocityKernel` is the planar Stokes velocity kernel for the sign in the
  displayed convolution. Indeed \(\Psi=|x|^2(\log|x|-1/2)/(8\pi)\) is a
  fundamental solution of the bi-Laplacian and the displayed convolution
  gives the kernel \(\delta_{ij}\Gamma+\partial_i\partial_j\Psi\), up to a
  constant matrix. With the usual sign for \(\Delta\), the displayed PDE
  reverses the overall sign of this velocity kernel. Either sign gives the
  same square-integrability claim.
* `velocityGradient` convolves the first derivatives of that kernel with
  the force. These distributional first derivatives are the ordinary
  derivatives off the origin, with locally integrable kernels. This
  formulates the gradient directly when an undifferentiated logarithmic
  convolution requires a normalization. For example, for large `|y|` one can
  subtract `velocityKernel i j (-y)` from the velocity convolution kernel
  `velocityKernel i j (x - y)` without changing the gradient. The kernels
  in the two tested fields are locally integrable and bounded outside a neighborhood of zero,
  so their integrals against an integrable force are defined almost everywhere.
  Values assigned to the kernels at the single point zero have no effect.
* The higher-dimensional formula and the request for suggestions about a
  proof method impose no conditions on the two-dimensional claim.
-/

namespace OMA.S_mo_414667

open MeasureTheory
open scoped ContDiff

abbrev Plane := ℝ × ℝ

def coord (j : Fin 2) (x : Plane) : ℝ :=
  if j = 0 then x.1 else x.2

def axis (j : Fin 2) : Plane :=
  if j = 0 then (1, 0) else (0, 1)

def radiusSq (x : Plane) : ℝ :=
  x.1 ^ 2 + x.2 ^ 2

def HasWeakPartial (g h : Plane → ℝ) (j : Fin 2) : Prop :=
  ∀ φ : Plane → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, g x * fderiv ℝ φ x (axis j)) = - ∫ x, h x * φ x

def InW11 (f : Plane → Fin 2 → ℝ) : Prop :=
  ∀ i, Integrable (fun x => f x i) ∧
    ∀ j, ∃ h : Plane → ℝ, Integrable h ∧ HasWeakPartial (fun x => f x i) h j

noncomputable def pressure (f : Plane → Fin 2 → ℝ) (x : Plane) : ℝ :=
  (∫ y, ∑ j : Fin 2, (coord j (x - y) / radiusSq (x - y)) * f y j) / (2 * Real.pi)

noncomputable def velocityKernel (i j : Fin 2) (x : Plane) : ℝ :=
  ((if i = j then -Real.log (Real.sqrt (radiusSq x)) else 0) +
    coord i x * coord j x / radiusSq x) / (4 * Real.pi)

noncomputable def velocityGradient (f : Plane → Fin 2 → ℝ) (i k : Fin 2)
    (x : Plane) : ℝ :=
  ∫ y, ∑ j : Fin 2, fderiv ℝ (velocityKernel i j) (x - y) (axis k) * f y j

theorem main : ∀ f : Plane → Fin 2 → ℝ, InW11 f →
    MemLp (pressure f) 2 volume ∧ ∀ i k, MemLp (velocityGradient f i k) 2 volume := by
  sorry

end OMA.S_mo_414667
