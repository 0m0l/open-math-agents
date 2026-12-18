import Mathlib

/-! # Moduli space of isotropic convex bodies?
https://mathoverflow.net/questions/331587
-/
namespace OMA.S_mo_331587
open TopologicalSpace MeasureTheory
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def Isotropic {n : ℕ} (K : NonemptyCompacts (E n)) : Prop :=
  Convex ℝ (K : Set (E n)) ∧ (interior (K : Set (E n))).Nonempty ∧ volume (K : Set (E n)) = 1 ∧
  (∫ x in (K : Set (E n)), x) = 0 ∧ ∃ c : ℝ, 0 < c ∧ ∀ u : E n,
    (∫ x in (K : Set (E n)), (inner ℝ x u)^2) = c * ‖u‖^2
abbrev Body (n : ℕ) := {K : NonemptyCompacts (E n) // Isotropic K}
def rel {n : ℕ} (K L : Body n) : Prop := ∃ g : E n ≃ₗᵢ[ℝ] E n, g '' (K.val : Set (E n)) = (L.val : Set (E n))
abbrev Moduli (n : ℕ) := Quot (@rel n)
theorem main : ∀ n : ℕ, 0 < n → ∃ m : MetricSpace (Moduli n), ∀ K L : Body n,
    @dist _ m.toDist (Quot.mk rel K) (Quot.mk rel L) = Metric.hausdorffDist
      (Set.range fun g : E n ≃ₗᵢ[ℝ] E n => L.val.map g g.continuous)
      (Set.range fun g : E n ≃ₗᵢ[ℝ] E n => K.val.map g g.continuous) := by sorry
end OMA.S_mo_331587
