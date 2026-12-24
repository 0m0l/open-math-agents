import Mathlib

/-!
# Integral trajectories and separatrices of rational vector fields

A closed set contains a short analytic arc in the field direction at each
regular nonzero point. At a pole of order m it contains such an arc in each
of the m + 1 outgoing directions specified by the leading Laurent coefficient.
The conjecture says that the set contains the forward integral trajectories
from its regular points and the outgoing separatrices from its poles.

The field is given by coprime complex polynomials. Near a pole the forward
time parameter is s = t^(m + 1)/(m + 1), so the separatrix satisfies
γ'(t) = t^m V(γ(t)) and has the prescribed nonzero initial velocity.

Source: https://mathoverflow.net/questions/378363
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_378363

open Filter Set
open scoped Topology

noncomputable def field (p q : Polynomial ℂ) (z : ℂ) : ℂ :=
  p.eval z / q.eval z

def HasPole (p q : Polynomial ℂ) (z : ℂ) (m : ℕ) (c : ℂ) : Prop :=
  q.eval z = 0 ∧ 0 < m ∧ c ≠ 0 ∧
    Tendsto (fun w ↦ field p q w * (w - z) ^ m) (𝓝[≠] z) (𝓝 c)

/-- A forward arc based at z with the specified initial derivative. -/
def HasTangentArc (S : Set ℂ) (z v : ℂ) : Prop :=
  ∃ (T : ℝ) (γ : ℝ → ℂ), 0 < T ∧ γ 0 = z ∧
    HasDerivAt γ v 0 ∧ AnalyticOnNhd ℝ γ (Ico 0 T) ∧ MapsTo γ (Ico 0 T) S

def FollowsField (p q : Polynomial ℂ) (γ : ℝ → ℂ) (m : ℕ) (T : ℝ) : Prop :=
  ContinuousOn γ (Ico 0 T) ∧
    ∀ t ∈ Ioo 0 T, q.eval (γ t) ≠ 0 ∧
      HasDerivAt γ ((t : ℂ) ^ m * field p q (γ t)) t

theorem main :
    ∀ (p q : Polynomial ℂ), q ≠ 0 → IsCoprime p q → ∀ S : Set ℂ, IsClosed S →
      (∀ z ∈ S, q.eval z ≠ 0 → p.eval z ≠ 0 → HasTangentArc S z (field p q z)) →
      (∀ z ∈ S, ∀ (m : ℕ) (c v : ℂ), HasPole p q z m c →
        v ^ (m + 1) = c → HasTangentArc S z v) →
      (∀ (γ : ℝ → ℂ) (T : ℝ), 0 < T → γ 0 ∈ S →
        q.eval (γ 0) ≠ 0 → p.eval (γ 0) ≠ 0 →
        FollowsField p q γ 0 T → MapsTo γ (Ico 0 T) S) ∧
      (∀ (γ : ℝ → ℂ) (T : ℝ) (m : ℕ) (c v : ℂ), 0 < T → γ 0 ∈ S →
        HasPole p q (γ 0) m c → v ^ (m + 1) = c → HasDerivAt γ v 0 →
        FollowsField p q γ m T → MapsTo γ (Ico 0 T) S) := by
  sorry

end OMA.S_mo_378363
