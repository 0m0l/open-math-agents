import Mathlib

/-!
Source: https://mathoverflow.net/questions/291168
Credit: @Kay0k1

Critical coupling spectral measure argument, conditional on the two spectral inputs stated in the post: null spectral carrier and absence of atoms. Every absolutely continuous submeasure vanishes, and the measure is mutually singular with Lebesgue measure and atomless. This isolates the singular continuous conclusion without deriving the magnetic operator inputs or deciding other couplings.
-/

namespace OMA.S_mo_291168

theorem main :
    ∀ (μ : MeasureTheory.Measure ℝ) (S : Set ℝ), MeasurableSet S →
      MeasureTheory.volume S = 0 → μ Sᶜ = 0 → (∀ x : ℝ, μ {x} = 0) →
      μ.MutuallySingular MeasureTheory.volume ∧ MeasureTheory.NoAtoms μ ∧
      ∀ ν : MeasureTheory.Measure ℝ, ν ≤ μ → ν.AbsolutelyContinuous MeasureTheory.volume → ν = 0 := by
  sorry

end OMA.S_mo_291168
