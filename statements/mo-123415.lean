import Mathlib

/-!
# Optimal state as the input penalty tends to zero

Source: https://mathoverflow.net/questions/123415/optimal-control
Question by bob.
Credit: @Cameron-Lyons

The two states are x and y, the second being the penalized output. The input is
a real scalar. We impose controllability of (A,B), i.e. det[B,AB] ≠ 0. This covers
minimal realizations with output y and also the case c = 0 where the first state
is unobservable. There is no extra terminal or stability condition.

States are locally absolutely continuous, with the system equations holding almost
everywhere. Controls are locally square integrable. We express the infinite integral
by its upper bounds on all finite initial intervals, equivalently by the supremum
of these nondecreasing finite costs. We prove existence at every positive cost weight
and the pointwise limit of the state of any choice of optimal controls.
-/

namespace OMA.S_mo_123415

open Filter MeasureTheory Real Set
open scoped Topology

structure System where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  p : ℝ
  q : ℝ
  x₀ : ℝ
  y₀ : ℝ

structure Path where
  x : ℝ → ℝ
  y : ℝ → ℝ
  u : ℝ → ℝ

def System.D (s : System) : ℝ := s.c*s.p^2 + (s.d-s.a)*s.p*s.q - s.b*s.q^2

def System.admissible (s : System) (r : Path) : Prop :=
  r.x 0 = s.x₀ ∧ r.y 0 = s.y₀ ∧ ∀ T : ℝ, 0 < T →
    AbsolutelyContinuousOnInterval r.x 0 T ∧ AbsolutelyContinuousOnInterval r.y 0 T ∧
    IntervalIntegrable r.u volume 0 T ∧ IntervalIntegrable (fun t => (r.u t)^2) volume 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt r.x (s.a*r.x t + s.b*r.y t + s.p*r.u t) t ∧
      HasDerivAt r.y (s.c*r.x t + s.d*r.y t + s.q*r.u t) t

noncomputable def Path.cost (r : Path) (ε T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (r.y t)^2 + ε*(r.u t)^2

def System.optimal (s : System) (ε : ℝ) (r : Path) : Prop :=
  s.admissible r ∧ ∃ J : ℝ, (∀ T : ℝ, 0 < T → r.cost ε T ≤ J) ∧
    ∀ (w : Path) (C : ℝ), s.admissible w → (∀ T : ℝ, 0 < T → w.cost ε T ≤ C) → J ≤ C

/-- The limiting state at a fixed nonnegative time. -/
noncomputable def System.limitState (s : System) (t : ℝ) : ℝ × ℝ :=
  if t = 0 then (s.x₀,s.y₀)
  else if s.q = 0 then (0,0)
  else
    let e := s.c*s.p - s.a*s.q
    let k := if s.c = 0 then -s.a else |e/s.q|
    let z := (s.p*s.y₀ - s.q*s.x₀) / s.D * exp (-k*t)
    ((s.b*s.q - s.d*s.p - s.p*k)*z, (e - s.q*k)*z)

theorem main : ∀ s : System, s.D ≠ 0 →
    (∀ ε : ℝ, 0 < ε → ∃ r : Path, s.optimal ε r) ∧
    ∀ R : ℝ → Path, (∀ᶠ ε in 𝓝[>] (0 : ℝ), s.optimal ε (R ε)) →
      ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun ε => ((R ε).x t,(R ε).y t)) (𝓝[>] (0 : ℝ)) (𝓝 (s.limitState t)) := by
  sorry

end OMA.S_mo_123415

