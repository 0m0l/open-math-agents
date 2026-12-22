import Mathlib

/-!
# Egorov's theorem

The question studies the exceptional set `E` in Egoroff's theorem on an interval: the set off which
an almost everywhere convergent sequence converges uniformly, of which only the smallness of its
measure is usually known. Formalized here: Egoroff's theorem itself: on a set of finite measure, an
almost everywhere convergent sequence of measurable functions converges uniformly off a measurable
set of measure at most `ε`, for every `ε > 0`.

Source: https://mathoverflow.net/questions/65029
-/

namespace OMA.S_mo_65029

theorem main : ∀ (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (f : ℕ → α → ℝ) (g : α → ℝ)
    (s : Set α), (∀ n, MeasureTheory.StronglyMeasurable (f n)) → MeasureTheory.StronglyMeasurable g →
    MeasurableSet s → μ s ≠ ⊤ →
    (∀ᶠ x in MeasureTheory.ae μ, x ∈ s → Filter.Tendsto (fun n => f n x) Filter.atTop (nhds (g x))) →
    ∀ ε : ℝ, 0 < ε → ∃ t ⊆ s, MeasurableSet t ∧ μ t ≤ ENNReal.ofReal ε ∧
      TendstoUniformlyOn f g Filter.atTop (s \ t) := by
  sorry

end OMA.S_mo_65029
