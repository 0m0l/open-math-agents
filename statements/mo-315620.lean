import Mathlib

/-!
Source: https://mathoverflow.net/questions/315620
Credit: @Kay0k1

Conditional generic-rank calculation for two split places, not an arithmetic Selmer theorem. For a global space of rank two over a fraction field and local target dimension the number of ordinary places, compute kernel rank including localization defect. Surjectivity gives the supersingular count; one deficient condition adds one.
-/

namespace OMA.S_mo_315620

theorem main :
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (L : V →ₗ[K] W) (s : ℕ),
    Module.finrank K V = 2 → Module.finrank K W + s = 2 →
    Module.finrank K (LinearMap.ker L) = s + (Module.finrank K W - Module.finrank K (LinearMap.range L)) ∧
    (Module.finrank K (LinearMap.ker L) = s ↔ Function.Surjective L) := by
  sorry

end OMA.S_mo_315620
