import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.Bornology.Basic

/-!
# Can a wall built at speed 2 stop a fire of speed 1?

Source: https://arxiv.org/abs/2610.36919
Credit: @592pmp4wyd-dot

A fire starts from the unit disc and spreads at speed 1 in all directions
except across a barrier. A barrier is a rectifiable planar set whose part
reached by the fire up to time `t` has length at most `2 * t`. The claim is
that no such barrier keeps the burned region bounded (Bressan's fire problem
at the threshold value `lambda = 2`).

Formalization choices:
* The plane is `EuclideanSpace ℝ (Fin 2)` and the fire starts from the
  closed unit disc `Metric.closedBall 0 1`.
* A point is burned by time `t` if a `1`-Lipschitz path (speed at most 1)
  starting in the closed unit disc reaches it at some time `s ≤ t` without
  meeting the barrier on `[0, t]` (staying put after arrival shows the
  avoidance window `[0, t]` is equivalent to avoidance up to arrival).
* "Rectifiable" is the standard `1`-rectifiability: up to an
  `ℋ¹`-null set, the barrier is covered by countably many Lipschitz images
  of the real line.
* "The part reached by the fire up to time `t` has length at most `2 * t`"
  is Bressan's formulation
  `ℋ¹ (Γ ∩ closure (burned Γ t)) ≤ 2 * t` for every `t ≥ 0`, where the
  closure accounts for barrier points the fire has just reached.
* "Keeps the burned region bounded" is `Bornology.IsBounded` of the union
  of the burned regions over all `t ≥ 0`; the theorem denies this.
-/

namespace OMA.S_g_bressan_fire

open MeasureTheory

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A planar set is rectifiable if, up to a set of `1`-dimensional Hausdorff
measure zero, it is covered by countably many Lipschitz images of `ℝ`. -/
def IsRectifiable (Γ : Set Plane) : Prop :=
  ∃ (f : ℕ → ℝ → Plane) (K : ℕ → NNReal),
    (∀ n, LipschitzWith (K n) (f n)) ∧
      μH[1] (Γ \ ⋃ n, Set.range (f n)) = 0

/-- The region burned by time `t`: points reachable from the closed unit
disc by a path of speed at most `1` that avoids the barrier `Γ`. -/
def burned (Γ : Set Plane) (t : ℝ) : Set Plane :=
  {x | ∃ γ : ℝ → Plane, LipschitzWith 1 γ ∧ γ 0 ∈ Metric.closedBall 0 1 ∧
    (∃ s ∈ Set.Icc 0 t, γ s = x) ∧ ∀ s ∈ Set.Icc 0 t, γ s ∉ Γ}

/-- A barrier built at speed at most `lam`: at every time `t ≥ 0`, the part
of the barrier reached by the fire has length at most `lam * t`. -/
def Admissible (lam : ℝ) (Γ : Set Plane) : Prop :=
  ∀ t ≥ 0, μH[1] (Γ ∩ closure (burned Γ t)) ≤ ENNReal.ofReal (lam * t)

/-- Bressan's fire problem at `lambda = 2`: no rectifiable barrier built at
speed `2` keeps the region burned by a fire of speed `1`, starting from the
unit disc, bounded. -/
theorem main : ∀ (Γ : Set Plane), IsRectifiable Γ → Admissible 2 Γ →
    ¬ Bornology.IsBounded (⋃ t ≥ 0, burned Γ t) := by
  sorry

end OMA.S_g_bressan_fire
