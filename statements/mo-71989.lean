import Mathlib

/-!
Source: https://mathoverflow.net/questions/71989

The post asks whether its constrained-trajectory equation reduces to the
standard law for a unit mass on a fixed rail in flat three-dimensional
space with potential `V(x) = -x₃`. We state the claimed equivalence on
regular parts of smooth trajectories, where the post defines its unit
tangent. For the standard law, the rail reaction can supply any force
orthogonal to the tangent, as described in the author's comments.

With velocity `v ≠ 0` and the constant gravitational force `X`, the
post's right-hand side is `(X · v)/(v · v)` times `v`. The standard
force balance is acceleration equal to `X` plus a reaction orthogonal
to `v`. Coordinates are indexed from zero, so the vertical coordinate
is index two. The initial rest condition in the post concerns the later
time minimization problem, while this question compares trajectory laws.
-/

namespace OMA.S_mo_71989

abbrev Curve := Fin 3 → ℝ → ℝ

noncomputable def velocity (γ : Curve) (t : ℝ) (i : Fin 3) : ℝ :=
  deriv (γ i) t

noncomputable def acceleration (γ : Curve) (t : ℝ) (i : Fin 3) : ℝ :=
  deriv (fun s => velocity γ s i) t

def dot (v w : Fin 3 → ℝ) : ℝ :=
  v 0 * w 0 + v 1 * w 1 + v 2 * w 2

def gravity : Fin 3 → ℝ := ![0, 0, -1]

def PostLaw (I : Set ℝ) (γ : Curve) : Prop :=
  ∀ t ∈ I, ∀ i : Fin 3,
    acceleration γ t i =
      (dot gravity (velocity γ t) / dot (velocity γ t) (velocity γ t)) * velocity γ t i

def RailLaw (I : Set ℝ) (γ : Curve) : Prop :=
  ∀ t ∈ I, ∃ reaction : Fin 3 → ℝ,
    dot reaction (velocity γ t) = 0 ∧
    ∀ i : Fin 3, acceleration γ t i = gravity i + reaction i

theorem main :
    ∀ (I : Set ℝ) (γ : Curve), IsOpen I → Set.OrdConnected I → I.Nonempty →
      (∀ i : Fin 3, ContDiffOn ℝ ⊤ (γ i) I) →
      (∀ t ∈ I, velocity γ t ≠ 0) →
      (PostLaw I γ ↔ RailLaw I γ) := by
  sorry

end OMA.S_mo_71989
