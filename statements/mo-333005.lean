import Mathlib
/-! Hilbert class fields and transfer — https://mathoverflow.net/questions/333005
We take the Hilbert class fields with their Artin isomorphisms as data. -/
namespace OMA.S_mo_333005
open scoped NumberField

theorem main : ∀ (k K : Type*) [Field k] [Field K] [NumberField k] [NumberField K] [Algebra k K]
    (Hk HK : Type*) [Field Hk] [Field HK] [Algebra k Hk] [Algebra K HK]
    [FiniteDimensional k Hk] [FiniteDimensional K HK] [IsGalois k Hk] [IsGalois K HK]
    (ak : ClassGroup (𝓞 k) ≃* (Hk ≃ₐ[k] Hk)) (aK : ClassGroup (𝓞 K) ≃* (HK ≃ₐ[K] HK)),
    ∃ T : (Hk ≃ₐ[k] Hk) →* (HK ≃ₐ[K] HK), ∀ (I : (nonZeroDivisors (Ideal (𝓞 k))))
      (J : (nonZeroDivisors (Ideal (𝓞 K)))), J.val = I.val.map (algebraMap (𝓞 k) (𝓞 K)) →
      T (ak (ClassGroup.mk0 I)) = aK (ClassGroup.mk0 J) := by sorry
end OMA.S_mo_333005
