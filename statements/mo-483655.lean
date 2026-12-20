import Mathlib

/-!
# Disjoint touching bodies of constant width

Source: https://mathoverflow.net/questions/483655
Credit: @sturdy4days

The question asks for the maximum as a function of the positive ambient dimension.
The candidate answer below uses a bounded search over finite systems of quadratic
inequalities in real coordinates. Each test is decidable by real quantifier elimination.
The idea of finite seed sets appears in desk note #837131 by @davidNbreslauer.
Here one point per ordered pair replaces the oriented support segments.
The bodies are allowed to have different shapes. Disjointness includes boundaries,
and the central body may intersect any part of each of the other bodies.
-/

namespace OMA.S_mo_483655

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def WidthOne {d : ℕ} (K : Set (Space d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    ∀ u : Space d, ‖u‖ = 1 →
      IsGreatest {t : ℝ | ∃ x ∈ K, ∃ y ∈ K, t = inner ℝ (x - y) u} 1

def Attainable (d n : ℕ) : Prop :=
  ∃ (F : Set (Space d)) (B : Fin n → Set (Space d)),
    WidthOne F ∧ (∀ i, WidthOne (B i)) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    ∀ i, (F ∩ B i).Nonempty

/-- The points on the diagonal are contacts. Each row has diameter at most one.
Opposite entries off the diagonal must be more than two units apart. -/
def PointTest (d n : ℕ) : Prop :=
  ∃ p : Fin n → Fin n → Space d,
    (∀ i j, dist (p i i) (p j j) ≤ 1) ∧
    (∀ i j k, dist (p i j) (p i k) ≤ 1) ∧
    ∀ i j, i ≠ j → 2 < dist (p i j) (p j i)

noncomputable def answer (d : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (PointTest d) (17 ^ d)

theorem main : ∀ d : ℕ, 0 < d → IsGreatest {n : ℕ | Attainable d n} (answer d) := by
  sorry

end OMA.S_mo_483655
