import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Sequences
import Mathlib.Topology.Bases
import Mathlib.Algebra.Ring.Int.Parity

/-!
# Which parts of free loop theory require compactness?

Source: Aloizio Macedo, https://mathoverflow.net/questions/207975 (CC BY-SA).
Credit: @NotAnonymous33

Here is a separation, with an exact spectrum of failure in one complete
noncompact manifold. Take the flat open Möbius band, the plane modulo
(x,z) ↦ (x+1,-z). The exponential map is injective on balls of radius
< 1/2 since every nonidentity deck motion moves every point by ≥ 1.
Nevertheless compactness of the base matters for the Palais–Smale
argument in closed geodesic theory. In the very same manifold it can
fail even at positive energy in some components and hold throughout others.

Global lifted H¹ loop coordinates in winding k are (x,y,u,v).
The starting point is (x,y/2). The two velocities are k+u and
(if k is even then 0 else -y)+v. Here H is the real Hilbert space
of mean-zero L²([0,1]) functions, or any separable Hilbert model of it.
Integration recovers precisely all H¹ paths with the required endpoints.
Deck translation is the only ambiguity. Thus these are ordinary Hilbert
coordinates, with the quotient topology. The lift norm from initial
value and L² velocity is uniformly equivalent to H¹ by the fundamental
theorem of calculus. Integrating squared speed gives E below by orthogonality.
Its half-gradient G uses the product scalar product in these coordinates.
Zero convergence is unchanged by the uniformly equivalent product norm.

Use representatives with x in [0,1], available for every loop. Energy
and the gradient norm are invariant under deck changes, and subsequence
convergence is tested in the actual quotient. Thus bad means failure
of Palais–Smale at level c in the winding-k component. The countable
base persists here. More generally second countability needs no compact
target: embed a second countable finite-dimensional manifold smoothly
in Euclidean space and use the H¹ subspace topology (the usual one,
by the interval Sobolev embedding and chain rule on compact loop images).
-/

namespace OMA.S_mo_207975

open Filter Set TopologicalSpace
open scoped Topology RealInnerProductSpace
noncomputable section

abbrev Lift (H : Type) := ℝ × ℝ × H × H
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def deck (m : ℤ) (p : Lift H) : Lift H :=
  (p.1 + m, if Even m then p.2.1 else -p.2.1,
    p.2.2.1, if Even m then p.2.2.2 else -p.2.2.2)

def related (p q : Lift H) : Prop := ∃ m : ℤ, deck m p = q

abbrev Loops (H : Type) [NormedAddCommGroup H] :=
  Quot (related (H := H))

def project (p : Lift H) : Loops H := Quot.mk related p

def G (k : ℤ) (p : Lift H) : Lift H :=
  (0, if Even k then 0 else p.2.1, p.2.2)

def E (k : ℤ) (p : Lift H) : ℝ :=
  (k : ℝ)^2 + (G k p).2.1^2 + ‖p.2.2.1‖^2 + ‖p.2.2.2‖^2

def pair (p q : Lift H) : ℝ :=
  p.1 * q.1 + p.2.1 * q.2.1 + ⟪p.2.2.1,q.2.2.1⟫ + ⟪p.2.2.2,q.2.2.2⟫

def bad (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : ℤ) (c : ℝ) : Prop :=
  ∃ u : ℕ → Lift H, (∀ n, (u n).1 ∈ Icc 0 1) ∧
    Tendsto (E k ∘ u) atTop (𝓝 c) ∧ Tendsto (G k ∘ u) atTop (𝓝 0) ∧
    ¬∃ (φ : ℕ → ℕ) (q : Loops H), StrictMono φ ∧
      Tendsto (project ∘ u ∘ φ) atTop (𝓝 q)

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SecondCountableTopology H],
    SecondCountableTopology (Loops H) ∧
    (∀ p : Lift H, ∃ q : Lift H, project p = project q ∧ q.1 ∈ Icc 0 1) ∧
    ∀ k : ℤ, (∀ p q : Lift H, HasDerivAt (fun t : ℝ => E k (p + t • q))
      (2 * pair (G k p) q) 0) ∧
    ∀ c : ℝ, bad H k c ↔ Even k ∧ c = (k : ℝ)^2 := by
  sorry

end
end OMA.S_mo_207975
