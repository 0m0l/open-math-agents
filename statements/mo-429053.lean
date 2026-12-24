import Mathlib

/-!
# Stable sets at a degenerate point of a generically Morse–Bott critical axis
Source: https://mathoverflow.net/questions/429053
Credit: @dzako

For every nonnegative parameter and every normal dimension, consider a
quartic polynomial on a real axis times Euclidean normal space. The
directional derivative identifies its Euclidean gradient. The derivative
of that gradient on the axis gives the same normal Hessian for every
parameter. For positive parameters the axis is exactly the critical locus.

The theorem identifies the entire forward basin of the origin and gives
its Hausdorff dimension. At zero parameter the stable set is a double
cone. Strictly between zero and one it has interior. At and above one it
is the normal hyperplane. This shows how the dimension can change while
the critical submanifold and all its normal Hessians stay fixed.

For general continuous time maps the stable set is a countable intersection
of increasing countable unions of closed sets. This describes its Borel
complexity without requiring a classification of all analytic singularities.
-/

noncomputable section
namespace OMA.S_mo_429053
open MeasureTheory Set Filter Metric
open scoped Topology InnerProductSpace ENNReal
variable {k : ℕ}

abbrev Normal (k : ℕ) := EuclideanSpace ℝ (Fin k)

abbrev Domain (k : ℕ) := ℝ × Normal k

def potential (a : ℝ) (z : Domain k) : ℝ :=
  -(z.1^2 * ‖z.2‖^2)/2 - a*‖z.2‖^4/4

def grad (a : ℝ) (z : Domain k) : Domain k :=
  (-z.1*‖z.2‖^2, (-(z.1^2 + a*‖z.2‖^2)) • z.2)

def Trajectory (a : ℝ) (u : ℝ → Domain k) : Prop :=
  Continuous u ∧ ∀ t, 0 ≤ t → HasDerivAt u (grad a (u t)) t

def stableSet (a : ℝ) (k : ℕ) : Set (Domain k) :=
  {z | ∃ u : ℝ → Domain k, u 0=z ∧ Trajectory a u ∧ Tendsto u atTop (𝓝 0)}

def ForwardExistence : Prop :=
  ∀ {k : ℕ} (a : ℝ) (ha : 0 ≤ a) (z : Domain k),
    ∃ u : ℝ → Domain k, u 0=z ∧ Trajectory a u

def GradientIdentity : Prop :=
  ∀ {k : ℕ} (a : ℝ) (z h : Domain k),
    HasDerivAt (fun t : ℝ => potential a (z+t • h))
      ((grad a z).1*h.1+inner ℝ (grad a z).2 h.2) 0

def NormalHessian : Prop :=
  ∀ {k : ℕ} (a x : ℝ) (h : Domain k),
    HasDerivAt (fun t : ℝ => grad a (((x,0):Domain k)+t • h)) (0,-x^2 • h.2) 0

def AnalyticPotentials : Prop :=
  ∀ {k : ℕ} (a : ℝ),
    AnalyticOnNhd ℝ (@potential k a) Set.univ

def CriticalLocus : Prop :=
  ∀ {k : ℕ} (a : ℝ) (ha : 0 < a) (z : Domain k),
    grad a z=0 ↔ z.2=0

def CompleteStableSets : Prop :=
  ∀ {k : ℕ} (a : ℝ) (ha : 0 ≤ a),
    stableSet a k = if a=0 then {z : Domain k | z.1^2=‖z.2‖^2}
      else if a<1 then {z : Domain k | z.1^2 ≤ (1-a)*‖z.2‖^2}
      else {z : Domain k | z.1=0}

def StableDimensions : Prop :=
  ∀ (k : ℕ) (hk : 0 < k) (a : ℝ) (ha : 0 ≤ a),
    dimH (stableSet a k) = if 0<a ∧ a<1 then (k+1:ℕ) else (k:ℕ)

def GeneralStableSetStructure : Prop :=
  ∀ {E : Type*} [PseudoMetricSpace E] (F : ℝ → E → E) (p : E)
    (hc : ∀ t, Continuous (F t)),
    ∃ C : ℕ → ℕ → Set E, (∀ j N, IsClosed (C j N)) ∧ (∀ j, Monotone (C j)) ∧
      {x | Tendsto (fun t => F t x) atTop (𝓝 p)} = ⋂ j, ⋃ N, C j N

def ForwardUniqueness : Prop :=
  ∀ {k : ℕ} {u v : ℝ → Domain k} {a : ℝ} (hu : Trajectory a u)
    (hv : Trajectory a v) (hz : u 0=v 0) (t : ℝ) (ht : 0 ≤ t),
    u t=v t

theorem main :
    ForwardExistence ∧
    GradientIdentity ∧
    NormalHessian ∧
    AnalyticPotentials ∧
    CriticalLocus ∧
    CompleteStableSets ∧
    StableDimensions ∧
    GeneralStableSetStructure ∧
    ForwardUniqueness := by
  sorry

end OMA.S_mo_429053
end
