import Mathlib

namespace OMA.S_mo_395060

theorem main :
    ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      ∀ (f : ℝ → (SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ)),
        (∀ φ : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
          MeasureTheory.IntegrableOn (fun t => f t φ) (Set.Icc 0 T)) →
        ∃ Λ : SchwartzMap (ℝ × EuclideanSpace ℝ (Fin n)) ℂ →L[ℂ] ℂ,
          ∀ Φ : SchwartzMap (ℝ × EuclideanSpace ℝ (Fin n)) ℂ,
            ∃ slice : ℝ → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
              (∀ t x, slice t x = Φ (t, x)) ∧
              MeasureTheory.IntegrableOn (fun t => f t (slice t)) (Set.Icc 0 T) ∧
              Λ Φ = ∫ t in Set.Icc 0 T, f t (slice t) := by
  sorry

end OMA.S_mo_395060
