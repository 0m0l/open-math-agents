import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing

namespace OMA.S_arxiv_1909_11247

-- The two displayed commutation identities in the proof of Lemma 5.4.
-- The braid generator is sigma, and x, y are the adjacent Y generators.
theorem main : ∀ {R : Type*} [Ring R] (σ x y c : R)
    (hcentral : ∀ z : R, Commute c z) (hquad : σ * σ = 1 + c * σ)
    (hadj : y = σ * x * σ) (hxy : Commute x y),
    Commute σ (x + y) ∧ Commute σ (x * y) := by
  sorry

end OMA.S_arxiv_1909_11247
