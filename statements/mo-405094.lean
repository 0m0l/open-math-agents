import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic

/-!
# A third relation for the regular pentagon

Source https://mathoverflow.net/questions/405094
Question by Beni Bogosel. Argument and formalization by @siddsg7.

The extra datum is a derivative of ordinary mixed eigenvalues on
isosceles triangles. It requires no eigenfunction measurements. Keep
the triangle height cos(π/5) fixed and change the base length from
2 sin(π/5) to 2 sin(π/5) / √(1+s). Keep Dirichlet data at the base and
Neumann data on the two radii. Write κ(s) for the first eigenvalue.

We work directly with the pullback Rayleigh quotient. On the original
slice, take V to be H¹ with zero trace at the base, H to be real L²,
M the inclusion, and X and Y the weak derivatives parallel and
perpendicular to the bisector. The constant Jacobian cancels in the
quotient and the squared Y term picks up the factor 1+s. Thus level
below defines κ near 0 using only the original test space.

By dihedral symmetry the pentagon ground state restricts to the mixed
ground state after multiplication by √5. Indeed it has zero normal
derivative at both radial edges and is positive, hence is first.
The hypotheses below are normalization, the weak eigenvalue equation,
the spectral gap on the orthogonal complement (one can take
γ = 1 − λ₁/λ₂), and vanishing mixed energy in bisector coordinates by
reflection. The last is the symmetry relation already in the question.
The three integrals a,b,c are in the original axes, hence the rotation
and factor 1/5. The proof works for every realization of these data.

In addition to the exact formulas, we give a quadratic error estimate
for κ(s), enabling finite-difference reconstruction from eigenvalues.
We show that the three relations together determine the triple uniquely.
-/

namespace OMA.S_mo_405094

open Real

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def level (M X Y : V →ₗ[ℝ] H) (s : ℝ) : ℝ :=
  sInf {r | ∃ v : V, ‖M v‖ ^ 2 = 1 ∧
    r = ‖X v‖ ^ 2 + (1 + s) * ‖Y v‖ ^ 2}

noncomputable def θ : ℝ := π / 5

def Relations (l d a b c : ℝ) : Prop :=
  a + b = l / 5 ∧
  -a * sin (2 * θ) + b * sin (2 * θ) + 2 * c * cos (2 * θ) = 0 ∧
  a * sin θ ^ 2 + b * cos θ ^ 2 - c * sin (2 * θ) = d / 5

def Claim : Prop :=
  ∀ (V H : Type) [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M X Y : V →ₗ[ℝ] H) (u : V) (l γ : ℝ),
    0 < l → 0 < γ → ‖M u‖ ^ 2 = 1 →
    (∀ v, inner ℝ (X u) (X v) + inner ℝ (Y u) (Y v) = l * inner ℝ (M u) (M v)) →
    (∀ v, inner ℝ (M u) (M v) = 0 →
      l * ‖M v‖ ^ 2 ≤ (1 - γ) * (‖X v‖ ^ 2 + ‖Y v‖ ^ 2)) →
    inner ℝ (X u) (Y u) = 0 →
    let U := cos θ • X u - sin θ • Y u
    let W := sin θ • X u + cos θ • Y u
    let a := ‖U‖ ^ 2 / 5
    let b := ‖W‖ ^ 2 / 5
    let c := inner ℝ U W / 5
    let κ := level M X Y
    let d := deriv κ 0
    κ 0 = l ∧ HasDerivAt κ (‖Y u‖ ^ 2) 0 ∧
    (∀ s : ℝ, |s| ≤ γ / 4 →
      0 ≤ l + s * d - κ s ∧ l + s * d - κ s ≤ (2 * l / γ) * s ^ 2) ∧
    Relations l d a b c ∧
    (∀ x y z, Relations l d x y z → x = a ∧ y = b ∧ z = c) ∧
    a = ((l - d) * cos θ ^ 2 + d * sin θ ^ 2) / 5 ∧
    b = ((l - d) * sin θ ^ 2 + d * cos θ ^ 2) / 5 ∧
    c = (l - 2 * d) * sin θ * cos θ / 5

theorem main : Claim := by
  sorry

end OMA.S_mo_405094
