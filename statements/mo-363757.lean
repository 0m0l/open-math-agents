import Mathlib

namespace OMA.S_mo_363757

/-- There exists a compact convex polyhedron `P` in `ℝ³` that is not centrally symmetric
(hence not a parallelohedron) yet tiles `ℝ³` by congruent copies (isometries) with
pairwise disjoint interiors. -/
theorem main :
    ∃ (P : Set (Fin 3 → ℝ))
      (f : (ℤ × ℤ × ℤ × Bool) → (Fin 3 → ℝ) ≃ᵢ (Fin 3 → ℝ)),
      Convex ℝ P ∧
      IsCompact P ∧
      (¬ ∃ c : Fin 3 → ℝ, ∀ x : Fin 3 → ℝ, x ∈ P ↔ (fun i => 2 * c i - x i) ∈ P) ∧
      (⋃ idx, f idx '' P) = Set.univ ∧
      Pairwise (fun i j => Disjoint (interior (f i '' P)) (interior (f j '' P))) := by
  sorry

end OMA.S_mo_363757
