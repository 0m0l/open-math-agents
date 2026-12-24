import Mathlib

namespace OMA.S_mo_353374

structure FunctionLatticeNorm (Ω : Type*) [MeasurableSpace Ω] where
  norm : (Ω → ℝ) → ENNReal
  mono : ∀ f g : Ω → ℝ, (∀ ω, |f ω| ≤ |g ω|) → norm f ≤ norm g
  scale : ∀ (c : ℝ) (f : Ω → ℝ), norm (fun ω => c * f ω) = ENNReal.ofReal |c| * norm f
  countable_subadd : ∀ (f : Ω → ℝ) (g : ℕ → Ω → ℝ),
    (∀ ω, ENNReal.ofReal |f ω| ≤ ∑' n, ENNReal.ofReal |g n ω|) →
    norm f ≤ ∑' n, norm (g n)

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω]
      (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
      (X : FunctionLatticeNorm Ω)
      (p r : ℝ) (hp : 0 < p) (hpr : p < r)
      (C : ENNReal) (hC : C ≠ ⊤),
      (∀ A : Set Ω, MeasurableSet A →
        X.norm (Set.indicator A (fun _ => (1 : ℝ))) ≤ C * (μ A) ^ (1 / p)) →
      ∀ (f : Ω → ℝ), Measurable f →
        (∫⁻ ω, (ENNReal.ofReal |f ω|) ^ r ∂μ) ≠ ⊤ →
        X.norm f ≠ ⊤ := by
  sorry

end OMA.S_mo_353374
