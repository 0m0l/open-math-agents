import Mathlib

/-!
# Convex bodies that roll straight

Source: https://mathoverflow.net/questions/411941

The question asks for classes of convex bodies that can roll down an incline from rest
with a straight trace of point contacts and no slipping. We give a class beyond surfaces
of revolution about the rolling axis.

In coordinates with the plane at z = 0 and downhill along positive x, take gravity
to have components (g, 0, -n), with g and n positive. For every b ≥ 2, the uniform
solid cut out by the unit ball and the elliptic cylinder x² + (b y)² ≤ 1 is a convex
body. It can roll downhill from rest about the y direction with unique point contact
and sufficient static friction, although a quarter turn about its rolling axis does
not preserve the body.

The model is ideal rigid-body mechanics with static friction. In the exhibited motion
the center has height 1, the angular velocity lies along a principal axis, and the
contact is one unit directly below the center. Thus the force and torque equations
reduce to m a = m g + f and J α = -f, where f is the signed tangential reaction,
the normal reaction is m n, and J is the moment of inertia about the rolling axis.
The no-slip condition requires zero instantaneous velocity of the material point at
contact. The functions for position and angle are differentiated in real time.
-/

namespace OMA.S_mo_411941

open Set MeasureTheory

abbrev V := Fin 3 → ℝ

def vec (x y z : ℝ) : V := ![x, y, z]

def radialSq (p : V) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

def cylinderSq (b : ℝ) (p : V) : ℝ := p 0 ^ 2 + (b * p 1) ^ 2

def body (b : ℝ) : Set V := {p | radialSq p ≤ 1 ∧ cylinderSq b p ≤ 1}

noncomputable def rotateY (θ : ℝ) (p : V) : V :=
  vec (Real.cos θ * p 0 + Real.sin θ * p 2) (p 1)
    (-Real.sin θ * p 0 + Real.cos θ * p 2)

noncomputable def place (x θ : ℝ) (p : V) : V :=
  vec x 0 1 + rotateY θ p

noncomputable def mass (K : Set V) : ℝ := (volume K).toReal

noncomputable def inertiaY (K : Set V) : ℝ :=
  ∫ p in K, p 0 ^ 2 + p 2 ^ 2

/-- The first moments vanish and the y direction is a principal axis. -/
def CenteredPrincipal (K : Set V) : Prop :=
  (∀ i : Fin 3, (∫ p in K, p i) = 0) ∧
  (∫ p in K, p 0 * p 1) = 0 ∧ (∫ p in K, p 2 * p 1) = 0

/-- A fixed-axis straight roll on the incline with gravity (g, 0, -n). -/
def StraightRoll (K : Set V) (g n : ℝ) : Prop :=
  CenteredPrincipal K ∧
  ∃ (x θ v ω a α : ℝ → ℝ) (contact : ℝ → V) (f μ : ℝ),
    x 0 = 0 ∧ θ 0 = 0 ∧ v 0 = 0 ∧ ω 0 = 0 ∧
    StrictMonoOn x (Ici 0) ∧ 0 ≤ μ ∧ |f| ≤ μ * (mass K * n) ∧
    ∀ t : ℝ, 0 ≤ t →
      HasDerivAt x (v t) t ∧ HasDerivAt θ (ω t) t ∧
      HasDerivAt v (a t) t ∧ HasDerivAt ω (α t) t ∧
      mass K * a t = mass K * g + f ∧ inertiaY K * α t = -f ∧
      contact t ∈ K ∧ rotateY (θ t) (contact t) = vec 0 0 (-1) ∧
      place (x t) (θ t) (contact t) = vec (x t) 0 0 ∧
      (∀ p ∈ K, 0 ≤ place (x t) (θ t) p 2 ∧
        (place (x t) (θ t) p 2 = 0 ↔ p = contact t)) ∧
      (∀ i : Fin 3, HasDerivAt (fun s => place (x s) (θ s) (contact t) i) 0 t)

theorem main :
    ∀ b : ℝ, 2 ≤ b →
      IsCompact (body b) ∧ Convex ℝ (body b) ∧ (interior (body b)).Nonempty ∧
      (∃ p ∈ body b, rotateY (Real.pi / 2) p ∉ body b) ∧
      ∀ g n : ℝ, 0 < g → 0 < n → StraightRoll (body b) g n := by
  sorry

end OMA.S_mo_411941
