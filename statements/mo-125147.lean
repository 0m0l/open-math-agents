import Mathlib
open scoped ContDiff
open Set
noncomputable section
namespace OMA.S_mo_125147
namespace Periodic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Squared speed is Q x v + (D F x v)^2. The exact one-form is optional:
F = 0 permits any smooth periodic Riemannian metric. -/
structure DataG (E : Type) where
  Q : E → E → ℝ
  F : E → ℝ

def SmoothMetric (L : E → Prop) (g : DataG E) : Prop :=
  ContDiff ℝ ∞ (Function.uncurry g.Q) ∧ ContDiff ℝ ∞ g.F ∧
  (∀ x, ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, ∀ v, g.Q x v = B v v) ∧
  (∀ x v, v ≠ 0 → 0 < g.Q x v) ∧
  ∀ z, L z → (∀ x v, g.Q (x+z) v = g.Q x v) ∧
    ∃ a, ∀ x, g.F (x+z) = g.F x + a

/-- On every subarc test the chord in the graph of F against all constant
positive semidefinite minorants of Q along the subarc. Freezing Q with a
factor 1-ε gives such minorants on sufficiently short arcs. Each chord
test is bounded by arc length. b stores cumulative length bounds. -/
def Budget (g : DataG E) (c : ℝ → E) (b : ℝ → ℝ) : Prop :=
  ContinuousOn c (Icc 0 1) ∧ MonotoneOn b (Icc 0 1) ∧
  ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t →
    ∀ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ, (∀ v, 0 ≤ B v v) →
      (∀ r ∈ Icc s t, ∀ v, B v v ≤ g.Q (c r) v) →
      B (c t - c s) (c t - c s) + (g.F (c t) - g.F (c s))^2 ≤ (b t - b s)^2

def test (g : DataG E) (u : E → ℝ) : Prop :=
  ∀ c b, Budget g c b → |u (c 1) - u (c 0)| ≤ b 1 - b 0

/-- Dual intrinsic distance using functions whose increments are
bounded by lengths of joining curves. -/
def rho (g : DataG E) (p q : E) : ℝ :=
  sSup {r | ∃ u, test g u ∧ r = |u p - u q|}

/- For clarity, on the compact image of a curve Q is uniformly positive.
On a fine partition freeze (1-ε)Q separately on each piece. The budget
therefore bounds the sum of the frozen chord lengths in the graph of F.
Refining inside each piece gives the corresponding constant-metric
length there. Uniform comparison with the varying metric and ε → 0
give the intrinsic length bound. Conversely cumulative arc length is
a budget by the triangle inequality in each fixed seminorm. Thus the
distance to a fixed point is itself an admissible test function. -/

/-- Diameter on the quotient, taking the infimum over all lifts. -/
def diam (L : E → Prop) (d : E → E → ℝ) : ℝ :=
  sSup {r | ∃ p q, r = sInf {s | ∃ z, L z ∧ s = d p (q+z)}}

def cell (L : E → Prop) (d : E → E → ℝ) :=
  {p | ∀ z, L z → d p 0 ≤ d p z}

def coords (L : E → Prop) (φ : E ≃ E) : Prop :=
  ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ.symm ∧ ∀ p z, L z → φ (p+z) = φ p + z

/-- e identifies E with real coordinate space, carrying L to its integer
lattice. Pulling back by φ transports the distance on both arguments. -/
def question (n : ℕ) (R : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    (E → Prop) → (E → E → ℝ) → Prop) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] (Fin n → ℝ)) (L : E → Prop),
    (∀ z, L z ↔ ∀ i, ∃ a : ℤ, e z i = a) →
    ∀ g : DataG E, SmoothMetric L g → ∃ φ : E ≃ E, coords L φ ∧
      R E L (fun p q => rho g (φ p) (φ q))

def convexQuestion (n : ℕ) := question n fun _ _ _ L d => Convex ℝ (cell L d)
def balancedQuestion (n : ℕ) (k : ℝ) := question n fun _ _ _ L d =>
  ∀ v ∈ cell L d, ∀ p, d p (p+v) ≤ k * diam L d
end Periodic
open Periodic

theorem main : (¬ ∀ n : ℕ, 2 < n → convexQuestion n) ∧
    (¬ ∀ n : ℕ, 2 < n → ∃ k : ℝ, 0 ≤ k ∧ balancedQuestion n k) := by sorry
end OMA.S_mo_125147
