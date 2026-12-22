import Mathlib

/-!
# Strict Lorentz invariance of the action and canonical four-momentum

Source: https://mathoverflow.net/questions/512396
Credit: @kent234535

We set the speed of light to `c = 1` and use metric signature `(+, -, -, -)`.
The Lagrangians `L` and `L'` are expressed in the coordinate times of their
respective inertial frames. Strict invariance of the action for paths with
arbitrary endpoints implies that every timelike straight segment has the same
action in both frames. The coordinate-time integral is oriented by the traversal
of the path, including under time reversal. Signed parameter increments are
allowed, with the integration limits ordered by the initial and final endpoints.

At timelike velocities, each Lagrangian is continuous in the spacetime point
and differentiable in the spatial velocity. The covariance identity holds
pointwise along every timelike trajectory, including stationary paths. The
straight segments used to test invariance can have any timelike direction.
If the action is defined only for a fixed pair of endpoints, a boundary term
can leave the total action unchanged for that pair while changing the canonical
momentum.
-/

open scoped BigOperators

namespace OMA.S_mo_512396

noncomputable section

abbrev Space := Fin 3 → ℝ
abbrev Spacetime := ℝ × Space
abbrev Lagrangian := Spacetime → Space → ℝ

def eta (x y : Spacetime) : ℝ :=
  x.1 * y.1 - ∑ i, x.2 i * y.2 i

def IsLorentz (Λ : Spacetime ≃L[ℝ] Spacetime) : Prop :=
  ∀ x y, eta (Λ x) (Λ y) = eta x y

def Timelike (u : Spacetime) : Prop := 0 < eta u u

def velocity (u : Spacetime) : Space := u.1⁻¹ • u.2

def Regular (L : Lagrangian) : Prop :=
  ∀ x u, Timelike u →
    Continuous (fun y => L y (velocity u)) ∧ DifferentiableAt ℝ (L x) (velocity u)

def segmentAction (L : Lagrangian) (x u : Spacetime) (r : ℝ) : ℝ :=
  ∫ t in x.1..(x.1 + r * u.1),
    L (t, x.2 + (t - x.1) • velocity u) (velocity u)

def momentum (L : Lagrangian) (x : Spacetime) (v : Space) : Space :=
  fun i => fderiv ℝ (L x) v (Pi.single i 1)

def energy (L : Lagrangian) (x : Spacetime) (v : Space) : ℝ :=
  (∑ i, v i * momentum L x v i) - L x v

def fourMomentum (L : Lagrangian) (x : Spacetime) (v : Space) : Spacetime :=
  (energy L x v, momentum L x v)

theorem main :
    ∀ (L L' : Lagrangian) (Λ : Spacetime ≃L[ℝ] Spacetime),
      IsLorentz Λ → Regular L → Regular L' →
      (∀ x u, Timelike u → ∀ r, segmentAction L x u r =
        segmentAction L' (Λ x) (Λ u) r) →
      ∀ x u, Timelike u →
        fourMomentum L' (Λ x) (velocity (Λ u)) = Λ (fourMomentum L x (velocity u)) := by
  sorry

end

end OMA.S_mo_512396
