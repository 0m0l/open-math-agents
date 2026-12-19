import Mathlib
/-! # Support of Tor over affinoid algebras
Source: MathOverflow question 96688
Let k be a complete nonarchimedean normed field. A k-affinoid algebra is
a quotient of the algebra of power series in finitely many variables whose
coefficients tend to zero along the cofinite filter.
For every finitely presented A-module M, the maximal ideals x at which
the first Tor of A modulo x with M is nonzero are exactly those containing
some fixed ideal of A. This is the closed analytic zero locus of that ideal. -/
namespace OMA.S_mo_96688

theorem main :
    ∀ (k : Type _) [NormedField k] [IsUltrametricDist k] [CompleteSpace k]
      (A : Type _) [CommRing A] [Algebra k A],
      (∃ (n : ℕ) (B : Subalgebra k (MvPowerSeries (Fin n) k)),
        (∀ p : MvPowerSeries (Fin n) k,
          p ∈ B ↔ Filter.Tendsto (show (Fin n →₀ ℕ) → k from p)
            Filter.cofinite (nhds (0 : k))) ∧
        ∃ f : (↥B) →ₐ[k] A, Function.Surjective f) →
      ∀ (M : Type _) [AddCommGroup M] [Module A M] [Module.FinitePresentation A M],
        ∃ I : Ideal A, ∀ x : MaximalSpectrum A,
          (¬ CategoryTheory.Limits.IsZero
            (((CategoryTheory.Tor (ModuleCat A) 1).obj
              (ModuleCat.of A (A ⧸ x.asIdeal))).obj (ModuleCat.of A M))) ↔
            I ≤ x.asIdeal := by
  sorry

end OMA.S_mo_96688