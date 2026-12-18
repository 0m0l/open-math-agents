import Mathlib

/-!
# Entropy alone does not determine convergence of a PDE discretization

Source: https://mathoverflow.net/questions/432553

This answers the second bullet of the question, about what two-sided entropy
information alone can imply for convergence of a numerical approximation.
The Banach space is the space of real polynomials of degree at most two with
its coefficient maximum norm. Translation is the solution semigroup of the
transport equation ∂ₜu = ∂ₓu on this space. For the same compact family of
initial data, an exact Taylor step and a locally consistent two-step method
have different convergence behavior, even with exact starting values.
-/

namespace OMA.S_mo_432553

abbrev State := ℝ × ℝ × ℝ

/-- The polynomial represented by the coefficient vector. -/
def profile (u : State) (x : ℝ) : ℝ := u.1 + u.2.1 * x + u.2.2 * x ^ 2

/-- The spatial derivative in polynomial coordinates. -/
def spatial (u : State) : State := (u.2.1, 2 * u.2.2, 0)

/-- Translation by `t` in polynomial coordinates. -/
def flow (t : ℝ) (u : State) : State :=
  (u.1 + u.2.1 * t + u.2.2 * t ^ 2, u.2.1 + 2 * u.2.2 * t, u.2.2)

/-- Second-order Taylor update for transport on these data. -/
noncomputable def taylorStep (h : ℝ) (u : State) : State :=
  u + h • spatial u + (h ^ 2 / 2) • spatial (spatial u)

/-- Consistent two-step update with a root of modulus two. -/
def twoStep (h : ℝ) (previous current : State) : State :=
  (3 : ℝ) • current - (2 : ℝ) • previous - h • spatial current

/-- Closed form of the Taylor iterates. -/
def taylorApprox (h : ℝ) (u : State) (k : ℕ) : State := flow ((k : ℝ) * h) u

/-- Closed form of the two-step iterates, verified from the recurrence below. -/
def twoStepApprox (h : ℝ) (u : State) (k : ℕ) : State :=
  let v := flow ((k : ℝ) * h) u
  (v.1 - 3 * h ^ 2 * u.2.2 * ((2 : ℝ) ^ k - (k : ℝ) - 1), v.2)

/-- A nonconstant family of initial quadratic profiles. -/
def reachable (t : ℝ) : Set State :=
  (fun c : ℝ => flow t (0, 0, c)) '' Set.Icc 1 2

/-- A set of centers for open balls in the state-space norm. -/
def Covers (t ε : ℝ) (centers : Finset State) : Prop :=
  ∀ v ∈ reachable t, ∃ c ∈ centers, dist v c < ε

/-- Both methods have the same exact dynamics and hence the same reachable-set entropy.
The two-step method has a second-order local defect but fails to converge at time one. -/
theorem main :
    Function.Injective profile ∧
    Continuous (fun q : ℝ × State => flow q.1 q.2) ∧
    (∀ u, flow 0 u = u) ∧
    (∀ t s u, flow (t + s) u = flow t (flow s u)) ∧
    (∀ t u x, profile (flow t u) x = profile u (x + t)) ∧
    (∀ t u x,
      HasDerivAt (fun s => profile (flow s u) x) (profile (spatial (flow t u)) x) t ∧
      HasDerivAt (profile (flow t u)) (profile (spatial (flow t u)) x) x) ∧
    (∀ t ε, 0 < ε → ∃ centers, Covers t ε centers) ∧
    (∀ t ε, ε < 1 / 2 → ∀ centers, Covers t ε centers → 2 ≤ centers.card) ∧
    (∀ h u k, taylorApprox h u (k + 1) = taylorStep h (taylorApprox h u k)) ∧
    (∀ h u, twoStepApprox h u 0 = u ∧ twoStepApprox h u 1 = flow h u) ∧
    (∀ h u k, twoStepApprox h u (k + 2) =
      twoStep h (twoStepApprox h u k) (twoStepApprox h u (k + 1))) ∧
    (∀ h u k, taylorApprox h u (k + 2) -
      twoStep h (taylorApprox h u k) (taylorApprox h u (k + 1)) =
        (3 * h ^ 2 * u.2.2, 0, 0)) ∧
    (∀ n : ℕ, 5 ≤ n →
      taylorApprox (1 / (n : ℝ)) (0, 0, 1) n = flow 1 (0, 0, 1) ∧
      1 ≤ dist (twoStepApprox (1 / (n : ℝ)) (0, 0, 1) n) (flow 1 (0, 0, 1))) ∧
    Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds (0 : ℝ)) ∧
    ¬ Filter.Tendsto (fun n : ℕ => twoStepApprox (1 / (n : ℝ)) (0, 0, 1) n)
      Filter.atTop (nhds (flow 1 (0, 0, 1))) := by
  sorry

end OMA.S_mo_432553
