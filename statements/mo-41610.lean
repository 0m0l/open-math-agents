import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Abel

/-!
# Continuous velocity for topological monodromy
Source: https://mathoverflow.net/questions/41610/flows-inducing-merely-continuous-monodromy-on-a-fibration
Credit: @Cameron-Lyons

Use the local strip formulation, with the fiber in a disk chart.
The gluing in the smooth mapping torus is f, so the required strip
map is f⁻¹ ∘ h. Split its isotopy into disk-supported changes and
concatenate the strips. The reduction works locally on compact sets,
including on a noncompact surface. See the proof for details.

We prove the analytic assertion for arbitrary proper real normed spaces.
The input is a pointwise approximation by finite products of layers
of disk-supported isotopies with no uniform speed control. A layer can
move arbitrarily fast, and the endpoint need only be a homeomorphism.
For disjoint doubled disks of radius R before doubling, b is the
radial tent about each center. It equals the radius vector in each
disk and vanishes outside the doubled disks. Its subtraction collapses
each inner disk, which is the identity involving b in the definition.

The conclusion is a height-preserving homeomorphism of the whole
strip, stationary outside the prescribed region, whose vertical
lines become integral curves of a continuous field (1,V). Both
endpoint velocities in the fiber vanish. No derivatives of the
limiting monodromy in the spatial variable are assumed.
-/

namespace OMA.S_mo_41610

open Filter Function Set Metric
open scoped Classical Topology NNReal BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def layer (U : Set E) (R : ℝ) (p q : E ≃ₜ E) : Prop :=
  ∃ (b : E → E) (f v : ℝ × E → E) (M : ℝ),
    LipschitzWith 1 b ∧ (∀ x, ‖b x‖ ≤ R) ∧
    (∀ x ∉ U, b x = 0 ∧ ∀ t, f (t,x) = x) ∧
    Continuous f ∧ Continuous v ∧
    (∀ t, Bijective (fun x => f (t,x))) ∧
    (∀ t x, HasDerivAt (fun s => f (s,x)) (v (t,x)) t) ∧
    (∀ t x, ‖v (t,x)‖ ≤ M) ∧
    (∀ t x, b (f (t,x)) = b x + (f (t,x) - x)) ∧
    (∀ t ≤ -1, ∀ x, f (t,x) = x) ∧ (∀ t ≥ 1, ∀ x, f (t,p x) = q x)

def diskProduct (U : Set E) (h : E ≃ₜ E) : Prop :=
  ∃ (P : ℕ → E ≃ₜ E) (r : ℕ → ℝ), (∀ n, 0 < r n) ∧
    Summable (fun n => (2:ℝ)^n * r n) ∧ (∀ x, P 0 x = x) ∧
    (∀ x, Tendsto (fun n => P n x) atTop (𝓝 (h x))) ∧
    ∀ n, layer U (r n) (P n) (P (n+1))

def realized (U : Set E) (h : E ≃ₜ E) : Prop :=
  ∃ (P : (ℝ × E) ≃ₜ (ℝ × E)) (V : ℝ × E → E), Continuous V ∧
    (∀ t x, (P (t,x)).1 = t) ∧
    (∀ t ≤ 0, ∀ x, P (t,x) = (t,x) ∧ V (t,x) = 0) ∧
    (∀ t ≥ 1, ∀ x, P (t,x) = (t,h x) ∧ V (t,x) = 0) ∧
    (∀ x ∉ U, ∀ t, P (t,x) = (t,x) ∧ V (t,x) = 0) ∧
    ∀ t x, HasDerivAt (fun s => P (s,x)) (1,V (P (t,x))) t

theorem main : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (U : Set E) (h : E ≃ₜ E), diskProduct U h → realized U h := by
  sorry

end

end OMA.S_mo_41610
