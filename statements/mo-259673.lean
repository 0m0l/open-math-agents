import Mathlib

/-!
# Shortest curve that comes within epsilon of every point of a compact surface
Source: https://mathoverflow.net/questions/259673

The asker takes a compact connected surface `M` in `R^3` and `epsilon > 0`, and asks whether there is
a curve `gamma` in `M` of minimal length such that every point of `M` is within distance `epsilon`
of some point of the curve.

Claim formalized: let `M` be a nonempty compact subset of `R^3` in which any two points can be joined
by a rectifiable curve inside `M` (this holds for every compact connected smooth surface, with or
without boundary).  Then for every `epsilon > 0` there is a continuous rectifiable curve
`gamma : [0,1] -> M` whose range is `epsilon`-dense in `M`, and whose length (the total variation
`eVariationOn`, i.e. the Euclidean length) is at most the length of every other continuous
curve in `M` with `epsilon`-dense range.  So the minimum exists, in the class of rectifiable curves
(in general it is a polygonal-type curve with corners, not a smooth one).
-/

namespace OMA.S_mo_259673

/-- `gamma` is a continuous rectifiable curve on `[0,1]` lying in `M` and passing within `epsilon`
of every point of `M`. -/
def Admissible (M : Set (EuclideanSpace ℝ (Fin 3))) (ε : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ M) ∧
    eVariationOn γ (Set.Icc 0 1) ≠ ⊤ ∧ ∀ x ∈ M, ∃ t ∈ Set.Icc (0:ℝ) 1, dist (γ t) x ≤ ε

theorem main : ∀ (M : Set (EuclideanSpace ℝ (Fin 3))), IsCompact M → M.Nonempty →
    (∀ x ∈ M, ∀ y ∈ M, ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn γ (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ M) ∧ γ 0 = x ∧ γ 1 = y ∧
        eVariationOn γ (Set.Icc 0 1) ≠ ⊤) →
    ∀ ε : ℝ, 0 < ε →
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), Admissible M ε γ ∧
      ∀ γ' : ℝ → EuclideanSpace ℝ (Fin 3), Admissible M ε γ' →
        eVariationOn γ (Set.Icc 0 1) ≤ eVariationOn γ' (Set.Icc 0 1) := by
  sorry

end OMA.S_mo_259673
