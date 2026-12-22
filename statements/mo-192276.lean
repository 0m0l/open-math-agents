import Mathlib

/-! **Exotic actions of hyperbolic groups**
Source: https://mathoverflow.net/questions/192276

A special property forced by the action is ICC, strengthening the obstruction
from finite normal subgroups. Only faithfulness and the two-point case of high
transitivity are needed; hyperbolicity and the quasiconvex-orbit condition can
be dropped for this conclusion.
-/

namespace OMA.S_mo_192276

theorem main :
    ∀ (G : Type*) [Group G] (ρ : G →* Equiv.Perm ℤ),
      Function.Injective ρ →
      (∀ a b c d : ℤ, a ≠ b → c ≠ d → ∃ h : G, ρ h a = c ∧ ρ h b = d) →
      ∀ g : G, g ≠ 1 → Set.Infinite {k : G | ∃ h : G, h * g * h⁻¹ = k} := by
  sorry

end OMA.S_mo_192276
