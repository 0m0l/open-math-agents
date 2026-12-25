import Mathlib

/-!
Source: https://mathoverflow.net/questions/446187
Credit: @Kay0k1

Mode-action transport: reindex operators along any equivalence of mode labels. This gives inverse transports and preserves and reflects every intertwiner. Assumes the mode identification; no vertex identities or DS lift.
-/

namespace OMA.S_mo_446187

theorem main :
  ∀ (A B V W : Type) (e : A ≃ B) (ρ : A → V → V) (σ : A → W → W) (f : V → W),
    ((ρ ∘ e.symm) ∘ e = ρ) ∧
    ((∀ b x, f (ρ (e.symm b) x) = σ (e.symm b) (f x)) ↔
      ∀ a x, f (ρ a x) = σ a (f x)) := by
  sorry

end OMA.S_mo_446187
