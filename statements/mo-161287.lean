import Mathlib

/-!
# Independence ratios of K4-free planar graphs and matchstick graphs

Source: https://mathoverflow.net/questions/161287
Credit: @romechenko

The icosahedral graph attains the planar lower bound of one quarter
without containing a K4. For matchstick graphs the statement gives
the four-colour lower bound and the upper bound from a unit triangle.
-/

namespace OMA.S_mo_161287

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def PlaneDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Plane) : Prop :=
  Function.Injective p ∧
    (∀ a b v, G.Adj a b → v ≠ a → v ≠ b → p v ∉ segment ℝ (p a) (p b)) ∧
    ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p c) (p d))

noncomputable def ratio {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  (G.indepNum : ℝ) / n

def planarRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧ G.CliqueFree 4 ∧
    (∃ p, PlaneDrawing G p) ∧ r = ratio G}

def matchstickRatios : Set ℝ :=
  {r | ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n ∧
    (∃ p, PlaneDrawing G p ∧ ∀ u v, G.Adj u v → dist (p u) (p v) = 1) ∧ r = ratio G}

theorem main :
    IsLeast planarRatios (1 / 4 : ℝ) ∧
    (∀ r ∈ matchstickRatios, (1 / 4 : ℝ) ≤ r) ∧ (1 / 3 : ℝ) ∈ matchstickRatios := by
  sorry

end OMA.S_mo_161287
