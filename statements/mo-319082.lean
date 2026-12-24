import Mathlib

/-!
# Approximation argument in graphical mean curvature flow

Source: https://mathoverflow.net/questions/319082

The question asks whether the approximation step in the proof of Ecker and Huisken's
Theorem 5.1 can be justified by Arzelà–Ascoli, and asks how to control the mixed
space and time derivatives. We formalize the quoted conclusion with the time interval
as printed: for an entire initially `C^{2,α}` graph, one can take solutions on
balls with radii tending to infinity and obtain an entire solution as their smooth
limit on each compact spatial set times `[0,T]`. The approximants use the initial
height as their initial and lateral boundary data. Uniform convergence at every
Fréchet derivative order expresses uniform convergence of all mixed derivatives.

The domain for the smooth limit includes time zero. The positive-time existence
assertion of Theorem 5.1 uses smoothness only for strictly positive time.
-/

open Filter Set
open scoped Topology NNReal ContDiff

namespace OMA.S_mo_319082

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev SpaceTime (n : ℕ) := Space n × ℝ

noncomputable def spatialPartial {n : ℕ} (i : Fin n) (f : Space n → ℝ) :
    Space n → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The second partial derivatives are locally Hölder of exponent `α`. -/
def HasInitialRegularity {n : ℕ} (α : ℝ≥0) (f : Space n → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧
  ∀ x : Space n, ∃ r : ℝ, 0 < r ∧
    ∀ i j : Fin n, ∃ C : ℝ≥0,
      HolderOnWith C α (spatialPartial i (spatialPartial j f)) (Metric.ball x r)

def nonnegativeTime (n : ℕ) : Set (SpaceTime n) :=
  univ ×ˢ Ici 0

def positiveTime (n : ℕ) : Set (SpaceTime n) :=
  univ ×ˢ Ioi 0

/-- The height equation for graphical mean curvature flow. -/
def SolvesHeightEquation {n : ℕ} (s : Set (SpaceTime n)) (u : SpaceTime n → ℝ) : Prop :=
  ∀ z ∈ s,
    let height := fun x => u (x, z.2)
    let grad := fun i => spatialPartial i height z.1
    fderiv ℝ u z (0, 1) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((if i = j then 1 else 0) - grad i * grad j / (1 + ∑ k, grad k ^ 2)) *
          spatialPartial i (spatialPartial j height) z.1

def IsBallSolution {n : ℕ} (u₀ : Space n → ℝ) (R : ℝ) (u : SpaceTime n → ℝ) : Prop :=
  let ball := Metric.ball (0 : Space n) R
  let closedBall := Metric.closedBall (0 : Space n) R
  ContDiffOn ℝ ∞ u (ball ×ˢ Ioi 0) ∧
  ContinuousOn u (closedBall ×ˢ Ici 0) ∧
  SolvesHeightEquation (ball ×ˢ Ioi 0) u ∧
  (∀ x ∈ closedBall, u (x, 0) = u₀ x) ∧
  (∀ x : Space n, ‖x‖ = R → ∀ t ≥ 0, u (x, t) = u₀ x)

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ (α : ℝ≥0), 0 < α → α < 1 →
    ∀ u₀ : Space n → ℝ, HasInitialRegularity α u₀ →
    ∃ (R : ℕ → ℝ) (u : ℕ → SpaceTime n → ℝ) (w : SpaceTime n → ℝ),
      (∀ k, 0 < R k) ∧ StrictMono R ∧ Tendsto R atTop atTop ∧
      (∀ k, IsBallSolution u₀ (R k) (u k)) ∧
      ContDiffOn ℝ ∞ w (nonnegativeTime n) ∧
      (∀ x, w (x, 0) = u₀ x) ∧
      SolvesHeightEquation (positiveTime n) w ∧
      (∀ (K : Set (Space n)), IsCompact K → ∀ T : ℝ, 0 < T →
        ∀ m : ℕ, TendstoUniformlyOn
          (fun k => iteratedFDerivWithin ℝ m (u k)
            (Metric.ball 0 (R k) ×ˢ Ici 0))
          (iteratedFDerivWithin ℝ m w (nonnegativeTime n))
          atTop (K ×ˢ Icc 0 T)) := by
  sorry

end OMA.S_mo_319082
