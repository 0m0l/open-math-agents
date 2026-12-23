import Mathlib

/-!
# Determine a smooth sound-soft obstacle from one far-field pattern

Source: https://github.com/MColbrook/AIM/blob/main/problems/054-single-wave-obstacle.md
(AIM Open Applied Problems, problem 054; see also D. Colton and R. Kress, Looking Back on Inverse Scattering
Theory, SIAM Review 60 (2018), section 2).
Problem text: https://lefttosolve.com/p/single-far-field-sound-soft-obstacle
Credit: @heitorefernandes

Fix a wavenumber `k > 0` and an incident direction `d ∈ S²`. For a bounded domain `D ⊂ ℝ³` with smooth boundary
and connected exterior `ℝ³ ∖ closure D`, the total field `u = e^{i k d·x} + uˢ` solves `(Δ + k²) u = 0` in the
exterior and `u = 0` on the boundary of `D`, and the scattered field `uˢ` satisfies the Sommerfeld radiation
condition `r (∂_r uˢ - i k uˢ) → 0` as `r → ∞`, uniformly in the direction. Its far-field pattern `A_D(ω)`,
`ω ∈ S²`, is defined by `uˢ(r ω) = (e^{i k r} / r) (A_D(ω) + O(1 / r))` as `r → ∞`.

Question: for every `k > 0` and every `d ∈ S²`, does `A_{D₁}(ω) = A_{D₂}(ω)` for all `ω ∈ S²` imply `D₁ = D₂`?
The wavenumber and the incident direction are the same for both obstacles, and no bound on the size of the
obstacles is assumed.

Conventions of the Lean statement:
* `main` is the affirmative answer. The question is open; a refutation is a proof of the negation of `main`.
* A domain is an open connected set, so each obstacle is connected (and nonempty).
* The total field is a function `u : ℝ³ → ℂ` whose values inside `D` are not constrained. Its regularity is the
  classical one of Colton and Kress: twice continuously differentiable in the exterior and continuous up to the
  boundary. In this class the solution of the scattering problem exists and is unique.
* `main` takes the fields `u₁`, `u₂` and the far-field patterns `A₁`, `A₂` as given by their defining properties.
  Only the values of `A₁` and `A₂` on the unit sphere are used.
-/

namespace OMA.S_single_far_field_sound_soft_obstacle

open Filter Topology Asymptotics Laplacian
open scoped ContDiff

/-- Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- `D` is a bounded domain in `ℝ³` with smooth boundary and connected exterior: `D` is open, connected and
bounded, the exterior `ℝ³ ∖ closure D` is connected, and near every boundary point `x` the set `D` is the
region `{φ < 0}` of a smooth function `φ` whose derivative at `x` is not zero. -/
def IsObstacle (D : Set E3) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧ IsConnected (closure D)ᶜ ∧
    ∀ x ∈ frontier D, ∃ U ∈ 𝓝 x, ∃ φ : E3 → ℝ,
      ContDiff ℝ ∞ φ ∧ fderiv ℝ φ x ≠ 0 ∧ D ∩ U = {y | φ y < 0} ∩ U

/-- The incident plane wave `x ↦ e^{i k d·x}`. -/
noncomputable def planeWave (k : ℝ) (d : E3) (x : E3) : ℂ :=
  Complex.exp (Complex.I * ((k * inner ℝ d x : ℝ) : ℂ))

/-- The Sommerfeld radiation condition for `v`: `r (∂_r v - i k v) → 0` as `r = |x| → ∞`, uniformly in the
direction `x / |x|`. Here `∂_r v (x)` is the derivative of `v` at `x` in the direction `x / |x|`. -/
def IsRadiating (k : ℝ) (v : E3 → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : E3, R < ‖x‖ →
    ‖x‖ * ‖fderiv ℝ v x (‖x‖⁻¹ • x) - Complex.I * (k : ℂ) * v x‖ < ε

/-- `u` is the total field for the sound-soft obstacle `D`, the wavenumber `k` and the incident direction `d`:
`u` is twice continuously differentiable in the exterior `ℝ³ ∖ closure D` and continuous on `ℝ³ ∖ D`, it solves
the Helmholtz equation `Δ u + k² u = 0` in the exterior, it vanishes on the boundary of `D`, and the scattered
field `u - e^{i k d·x}` satisfies the Sommerfeld radiation condition. -/
def IsTotalField (k : ℝ) (d : E3) (D : Set E3) (u : E3 → ℂ) : Prop :=
  ContDiffOn ℝ 2 u (closure D)ᶜ ∧ ContinuousOn u Dᶜ ∧
    (∀ x ∈ (closure D)ᶜ, Δ u x + (k : ℂ) ^ 2 * u x = 0) ∧
    (∀ x ∈ frontier D, u x = 0) ∧
    IsRadiating k (fun x => u x - planeWave k d x)

/-- `A` is the far-field pattern in the direction `w` of the field `v`:
`v (r w) = (e^{i k r} / r) (A + O(1 / r))` as `r → ∞`. -/
def HasFarField (k : ℝ) (v : E3 → ℂ) (w : E3) (A : ℂ) : Prop :=
  (fun r : ℝ => (r : ℂ) * Complex.exp (-(Complex.I * (k : ℂ) * (r : ℂ))) * v (r • w) - A)
    =O[atTop] (fun r : ℝ => r⁻¹)

theorem main :
    ∀ (k : ℝ) (d : E3), 0 < k → ‖d‖ = 1 →
      ∀ (D₁ D₂ : Set E3) (u₁ u₂ : E3 → ℂ) (A₁ A₂ : E3 → ℂ),
        IsObstacle D₁ → IsObstacle D₂ →
        IsTotalField k d D₁ u₁ → IsTotalField k d D₂ u₂ →
        (∀ w : E3, ‖w‖ = 1 → HasFarField k (fun x => u₁ x - planeWave k d x) w (A₁ w)) →
        (∀ w : E3, ‖w‖ = 1 → HasFarField k (fun x => u₂ x - planeWave k d x) w (A₂ w)) →
        (∀ w : E3, ‖w‖ = 1 → A₁ w = A₂ w) →
        D₁ = D₂ := by
  sorry

end OMA.S_single_far_field_sound_soft_obstacle
