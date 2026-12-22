import Mathlib

/-!
# Linear summation of quasianalytic Taylor series in several variables

Source: https://mathoverflow.net/questions/145781

The question asks whether the linear summation formula for quasianalytic
Denjoy–Carleman Taylor series extends to several variables. For each positive
logarithmically convex weight sequence defining a quasianalytic class, there
is a single matrix of real weights. For each germ in the class on real
finite-dimensional space, the weighted Taylor sums converge to the function
on some neighborhood of the origin. The weight in each row is common to
all Taylor monomials of a given total degree.

The homogeneous term of degree `j` is expressed using the `j`th Fréchet
derivative at zero, evaluated on `j` copies of the argument. This is the
homogeneous Taylor polynomial multiplied by `j!`, which the weights absorb.
-/

namespace OMA.S_mo_145781

open Set Filter
open scoped ContDiff Topology

/-- Quasianalyticity, expressed as uniqueness for a flat function in the
Roumieu class on a connected interval. We only need the interval `(-2,2)`
and the special case of a single uniform derivative bound there. -/
def QuasianalyticWeight (M : ℕ → ℝ) : Prop :=
  ∀ g : ℝ → ℝ,
    ContDiffOn ℝ ∞ g (Ioo (-2 : ℝ) 2) →
    (∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ j t, t ∈ Ioo (-2 : ℝ) 2 → ‖iteratedDeriv j g t‖ ≤ A * B ^ j * M j) →
    (∀ j, iteratedDeriv j g 0 = 0) →
    EqOn g 0 (Ioo (-2 : ℝ) 2)

/-- Roumieu Denjoy–Carleman membership for a germ at zero. In finite
dimension the Fréchet derivative norm gives the same class as bounds
on mixed partial derivatives, up to a change of the exponential constant. -/
def InClass {d : ℕ} (M : ℕ → ℝ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ r A B : ℝ, 0 < r ∧ 0 < A ∧ 0 < B ∧
    ContDiffOn ℝ ∞ f (Metric.ball 0 r) ∧
    ∀ j x, x ∈ Metric.ball 0 r → ‖iteratedFDeriv ℝ j f x‖ ≤ A * B ^ j * M j

theorem main :
    ∀ M : ℕ → ℝ, (∀ j, 0 < M j) →
    (∀ j, M (j + 1) ^ 2 ≤ M j * M (j + 2)) →
    QuasianalyticWeight M →
    ∃ w : ℕ → ℕ → ℝ,
      ∀ (d : ℕ), 2 ≤ d → ∀ f : (Fin d → ℝ) → ℝ, InClass M f →
        ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.ball 0 r,
          Tendsto (fun i : ℕ => ∑ j ∈ Finset.range (i + 1),
            w i j * iteratedFDeriv ℝ j f 0 (fun _ => x)) atTop (𝓝 (f x)) := by
  sorry

end OMA.S_mo_145781
