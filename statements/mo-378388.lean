import Mathlib

namespace OMA.S_mo_378388

noncomputable def hilbertTransform (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / Real.pi) * Filter.limUnder (nhdsWithin 0 (Set.Ioi 0))
    (fun ε => ∫ t in {t : ℝ | ε < |x - t|}, f t / (x - t))

theorem main :
    ∀ δ : ℝ, (1 / 2 : ℝ) ≤ δ →
      ∃ f : ℝ → ℝ,
        MeasureTheory.Integrable (fun x : ℝ => (f x) ^ 2 * (1 + x ^ 2) ^ δ) ∧
        ¬ MeasureTheory.Integrable (fun x : ℝ => (hilbertTransform f x) ^ 2 * (1 + x ^ 2) ^ δ) := by
  sorry

end OMA.S_mo_378388
