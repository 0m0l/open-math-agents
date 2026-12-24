import Mathlib

namespace OMA.S_mo_61062

/-- For a finite Galois extension `L / K`, the Galois group `L ≃ₐ[K] L` acts trivially on the
underlying topological space `PrimeSpectrum L`, yet acts freely and transitively on the `F`-points
`L →ₐ[K] F` (i.e., `Spec F → Spec L` over `Spec K`) for any field `F` over `K` admitting a
`K`-algebra embedding of `L` (MathOverflow 61062). -/
theorem main :
    ∀ (K L F : Type*) [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
      [FiniteDimensional K L] [IsGalois K L],
      (∀ (σ : L ≃ₐ[K] L) (p : PrimeSpectrum L), PrimeSpectrum.comap σ.toRingHom p = p) ∧
      (∀ (σ : L ≃ₐ[K] L) (φ : L →ₐ[K] F), φ.comp σ.toAlgHom = φ → σ = 1) ∧
      (∀ (φ₁ φ₂ : L →ₐ[K] F), ∃ σ : L ≃ₐ[K] L, φ₁.comp σ.toAlgHom = φ₂) := by
  sorry

end OMA.S_mo_61062
