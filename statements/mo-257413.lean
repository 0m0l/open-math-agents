import Mathlib

/-!
# Graphs quasi-isometric to a plane
Source: https://mathoverflow.net/questions/257413
Credit: @jaredwilder

READING CHOICES:
- The claim concerns arbitrary connected planar graphs, with no bounded-valency
  assumption; the original question explicitly allows varying degrees.
- Planarity uses a straight-line plane drawing with distinct vertices,
  no vertices in edge interiors, and no crossings between edge interiors.
  This is a sufficient geometric planarity model for the counterexamples.
- We use the path metric SimpleGraph.dist, with connectedness required.
- The integer square grid is quasi-isometric to the Euclidean plane.
  The stated grid coarse-equivalence inequalities (with ℓ1 lattice distance)
  express exactly this large-scale geometry.
- Coarse surjectivity need only reach a fixed distance D of every lattice site.
- Quadratic growth means the two-sided asymptotic bound c r² ≤ g_o(r) ≤ C r²
  for positive real constants, together with finite metric balls.
- It must hold for every base vertex o as requested.
-/

namespace OMA.S_mo_257413

def latticeDistance (a b : ℤ × ℤ) : ℕ :=
  (a.1 - b.1).natAbs + (a.2 - b.2).natAbs

def openSeg (p q : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {r | ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    r = ((1-t)*p.1+t*q.1, (1-t)*p.2+t*q.2)}

def HasPlanarDrawing {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ pos : V → ℝ × ℝ,
    Function.Injective pos ∧
    (∀ u v w : V, G.Adj u v → pos w ∉ openSeg (pos u) (pos v)) ∧
    (∀ u₁ v₁ u₂ v₂ : V, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
      (u₁ ≠ u₂ ∨ v₁ ≠ v₂) → (u₁ ≠ v₂ ∨ v₁ ≠ u₂) →
      openSeg (pos u₁) (pos v₁) ∩ openSeg (pos u₂) (pos v₂) = ∅)

def QuasiIsometricToGrid {V : Type} (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  ∃ (f : V → ℤ × ℤ) (A B D : ℕ), 0 < A ∧
    (∀ u v : V, latticeDistance (f u) (f v) ≤ A * G.dist u v + B ∧
      G.dist u v ≤ A * latticeDistance (f u) (f v) + B) ∧
    ∀ z : ℤ × ℤ, ∃ v : V, latticeDistance (f v) z ≤ D

def Ball {V : Type} (G : SimpleGraph V) (o : V) (r : ℕ) : Set V :=
  {v | G.dist o v ≤ r}

def HasQuadraticGrowth {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ o : V, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ r : ℕ, 1 ≤ r → (Ball G o r).Finite ∧
      c * (r : ℝ)^2 ≤ ((Ball G o r).ncard : ℝ) ∧
      ((Ball G o r).ncard : ℝ) ≤ C * (r : ℝ)^2

theorem main :
    ∀ (V : Type) (G : SimpleGraph V),
      HasPlanarDrawing G → QuasiIsometricToGrid G →
        HasQuadraticGrowth G := by
  sorry

end OMA.S_mo_257413
