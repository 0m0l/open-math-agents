import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# C² regularity of quadratic quantization distortion

Source: https://mathoverflow.net/questions/498800

For every positive number of sites in dimension two or three, let the sampling measure
have a nonnegative Lebesgue density on an open connected set, total mass one, and finite
second moment. Density values outside the set have no effect.

Write $V_i(x)$ for the strict Voronoi cell of site $i$. For a perturbation $h$ and
test vector $w$, define
$$S_x(h)[w] = 2 \sum_i \int
 (\mathbf{1}_{V_i(x+h)}(y) - \mathbf{1}_{V_i(x)}(y))
 \langle x_i-y, w_i\rangle \, d\mu(y).$$
The measure $d\mu$ is $g(y)\,dy$ restricted to the given set. The criterion for C²
regularity is the existence of a continuous bilinear field $B_x$ with
$\|S_x(h)-B_x(h)\|/\|h\|\to 0$ at each distinct-site configuration, where the numerator
uses the operator norm on the dual of the configuration space.
The Hessian entry for coordinates $a=(i,k)$ and $b$ is
$2\,\mathbf{1}_{a=b}\,\mu(V_i(x)) + \lim_{t\to 0} S_x(t e_b)[e_a]/t$.
-/

namespace OMA.S_mo_498800

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology RealInnerProductSpace

noncomputable section

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Config (d N : ℕ) := Fin N → Point d
abbrev Dual (d N : ℕ) := Config d N →L[ℝ] ℝ
abbrev Bilinear (d N : ℕ) := Config d N →L[ℝ] Dual d N

def distinct {d N : ℕ} : Set (Config d N) := {x | Function.Injective x}

def densityMeasure {d : ℕ} (E : Set (Point d)) (g : Point d → ℝ≥0) :
    Measure (Point d) :=
  (volume.restrict E).withDensity (fun y => (g y : ℝ≥0∞))

def squaredDistance {d : ℕ} (y z : Point d) : ℝ := ‖z - y‖ ^ 2

def distortion {d N : ℕ} [NeZero N] (μ : Measure (Point d)) (x : Config d N) : ℝ :=
  ∫ y, Finset.univ.inf' Finset.univ_nonempty (fun i => squaredDistance y (x i)) ∂μ

def cell {d N : ℕ} (x : Config d N) (i : Fin N) : Set (Point d) :=
  {y | ∀ j ≠ i, squaredDistance y (x i) < squaredDistance y (x j)}

def cellMass {d N : ℕ} (μ : Measure (Point d)) (x : Config d N) (i : Fin N) : ℝ :=
  μ.real (cell x i)

/-- The indicator of a strict Voronoi cell. -/
def mark {d N : ℕ} (x : Config d N) (i : Fin N) (y : Point d) : ℝ :=
  (cell x i).indicator (fun _ => 1) y

/-- A site vector acting on a perturbation by the inner product at that site. -/
def row {d N : ℕ} (i : Fin N) : Point d →L[ℝ] Dual d N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (innerSL ℝ p).comp (ContinuousLinearMap.proj i)
      map_add' := by intro p q; ext w; simp
      map_smul' := by intro a p; ext w; simp }

/-- Signed weighted measure of the parts of the cells crossed from `x` to `x + h`. -/
def cellSwitch {d N : ℕ} (μ : Measure (Point d)) (x h : Config d N) : Dual d N :=
  ∫ y, ∑ i : Fin N, (2 * (mark (x + h) i y - mark x i y)) • row i (x i - y) ∂μ

def diagonal {d N : ℕ} (μ : Measure (Point d)) (x : Config d N) : Bilinear d N :=
  ∑ i : Fin N, (2 * cellMass μ x i) • (row i).comp (ContinuousLinearMap.proj i)

/-- The criterion uses only ordinary volume integrals of the given density. -/
def ContinuousSwitchField {d N : ℕ} (μ : Measure (Point d))
    (B : Config d N → Bilinear d N) : Prop :=
  ContinuousOn B distinct ∧
    ∀ x ∈ distinct, Tendsto
      (fun h : Config d N => ‖h‖⁻¹ * ‖cellSwitch μ x h - B x h‖) (𝓝 0) (𝓝 0)

def coordinate {d N : ℕ} (a : Fin N × Fin d) : Config d N :=
  Pi.single a.1 (EuclideanSpace.single a.2 1)

def hessian {d N : ℕ} [NeZero N] (μ : Measure (Point d)) (x : Config d N)
    (a b : Fin N × Fin d) : ℝ :=
  fderiv ℝ (fderiv ℝ (distortion μ)) x (coordinate b) (coordinate a)

theorem main :
    ∀ (d N : ℕ) [NeZero N], (d = 2 ∨ d = 3) →
    ∀ (E : Set (Point d)) (g : Point d → ℝ≥0), IsOpen E → IsConnected E →
      AEMeasurable g (volume.restrict E) →
    let μ := densityMeasure E g
    μ Set.univ = 1 →
    Integrable (fun y => ‖y‖ ^ 2) μ →
      (ContDiffOn ℝ 2 (distortion (N := N) μ) distinct ↔
        ∃ B, ContinuousSwitchField (N := N) μ B) ∧
      (ContDiffOn ℝ 2 (distortion (N := N) μ) distinct →
        ∀ x ∈ distinct, ∀ a b : Fin N × Fin d,
          hessian μ x a b =
            (if a = b then 2 * cellMass μ x a.1 else 0) +
            limUnder (𝓝[≠] (0 : ℝ))
              (fun t => cellSwitch μ x (t • coordinate b) (coordinate a) / t)) := by
  sorry

end
end OMA.S_mo_498800
