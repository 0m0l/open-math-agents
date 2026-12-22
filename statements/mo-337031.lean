import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Data.Nat.Pairing

/-!
# The topology of geometric rough paths
Source: https://mathoverflow.net/questions/337031/is-the-space-of-p-geometric-rough-paths-is-homeomorphic-to-frechet-space
Credit: @Cameron-Lyons

Yes. With positive time and at least one spatial coordinate, the
based geometric p-rough path space with its p-variation topology
is homeomorphic to separable infinite-dimensional Hilbert space.
The zero-space case gives a singleton. Use "geometric" in the
usual sense of closure of smooth lifts. The weakly geometric
space can have a different topology.

We use Toruńczyk's characterization of Hilbert space, in the
form AR plus discrete approximation for a separable completely
metrizable space. We prove the characterization's two conditions
for all metric spaces with the following path operations. This
avoids any need for continuity of pointwise multiplication of
group-valued paths. The operations and their metric estimates
for every real 1 < p < ∞ are detailed in the proof file. For
p = 1 the closure in variation is already the Banach space of
integrals of L¹ velocities.

Read and draw are sampling in log coordinates on finite grids
and continuous bounded-length horizontal interpolation. Each
finite array is padded to a sequence. Splicing uses the increments
of one path up to a time and of the other thereafter. A pulse
replaces a shrinking initial segment with a small triangular
excursion in the first coordinate. Read its value at dyadic times
in that coordinate, with a positive normalization. The estimates
encode continuity at a path and small variation on initial intervals.
-/

namespace OMA.S_mo_337031

open Set Filter Function Metric Topology
open scoped Classical

noncomputable section

variable {X : Type} [MetricSpace X]

def sampled (read : ℕ → X → ℕ → ℝ) (draw : ℕ → (ℕ → ℝ) → X) : Prop :=
  (∀ n, Continuous (read n)) ∧ (∀ n, Continuous (draw n)) ∧
    ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ n ≥ N, ∀ z, dist z x < δ → dist (draw n (read n z)) x < ε

def splicing (s : X → X → ℝ → X) : Prop :=
  Continuous (fun z : X × X × ℝ => s z.1 z.2.1 z.2.2) ∧
  (∀ x y t, t ≤ 0 → s x y t = x) ∧ (∀ x y t, 1 ≤ t → s x y t = y) ∧
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ u v, dist u x < δ → dist v x < δ → ∀ t, dist (s u v t) x < ε

def pulses (put : ℕ → X → ℝ → X) (level : ℕ → X → ℝ) : Prop :=
  (∀ m, Continuous (fun z : X × ℝ => put m z.1 z.2)) ∧
  (∀ m x r, 0 < r → r ≤ 1 →
    level m (put m x r) = 0 ∧
    (∀ k > m, 0 < level k (put m x r)) ∧
    (dist (put m x r) x ≤ 1 → r ≤ level (m+1) (put m x r))) ∧
  ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ m ≥ N, ∀ y, dist y x < δ →
      level m y < ε ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → dist (put m y r) y ≤ r/4 + ε

def absoluteRetract (X : Type) [MetricSpace X] : Prop :=
  ∀ (Y : Type) [MetricSpace Y] (e : X → Y), IsClosedEmbedding e →
    ∃ r : Y → X, Continuous r ∧ LeftInverse r e

/-- We allow arbitrary compact domains, including the successive cubes.
Positive control functions describe approximation in the limitation topology. -/
def discreteApprox (X : Type) [MetricSpace X] : Prop :=
  ∀ (K : ℕ → Type) [∀ n, TopologicalSpace (K n)] [∀ n, CompactSpace (K n)]
    (f : ∀ n, K n → X), (∀ n, Continuous (f n)) →
    ∀ ε : X → ℝ, Continuous ε → (∀ x, 0 < ε x) →
      ∃ g : ∀ n, K n → X, (∀ n, Continuous (g n)) ∧
        (∀ n z, dist (g n z) (f n z) < ε (f n z)) ∧
        ∀ x : X, ∃ δ : ℝ, 0 < δ ∧ ∀ i j, ∀ u : K i, ∀ v : K j,
          dist (g i u) x < δ → dist (g j v) x < δ → i = j

theorem main :
    ∀ (X : Type) [MetricSpace X] [Nonempty X]
      [CompleteSpace X] [SecondCountableTopology X]
      (read : ℕ → X → ℕ → ℝ) (draw : ℕ → (ℕ → ℝ) → X)
      (s : X → X → ℝ → X) (put : ℕ → X → ℝ → X) (level : ℕ → X → ℝ),
      sampled read draw → splicing s → pulses put level →
      absoluteRetract X ∧ discreteApprox X := by
  sorry

end

end OMA.S_mo_337031
