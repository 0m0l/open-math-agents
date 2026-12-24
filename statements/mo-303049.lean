import Mathlib

/-!
Source: https://mathoverflow.net/questions/303049
Credit: @Kay0k1

Linear model for the point case of Bun for the trivial group: maps from the ground field into any direct sum factor through finite support at the generator, and these maps detect every nonzero linear morphism. Ordinary vector spaces only, not DG compact generation for general groups.
-/

namespace OMA.S_mo_303049

theorem main :
  ∀ (K : Type) [Field K] (I V W : Type) [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W],
    (∀ f : K →ₗ[K] (I →₀ K), ∃ s : Finset I, ∀ x i, i ∉ s → f x i = 0) ∧
    (∀ g : V →ₗ[K] W, g ≠ 0 → ∃ f : K →ₗ[K] V, g.comp f ≠ 0) := by
  sorry

end OMA.S_mo_303049
