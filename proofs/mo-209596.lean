import OMAStatements.S_mo_209596
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209596.main := by
  intro n k hk
  have h1 : ∀ j : ℕ, Module.finrank ℚ (⋀[ℚ]^j (Fin n → ℚ)) = n.choose j := by
    intro j
    rw [exteriorPower.finrank_eq, Module.finrank_fin_fun]
  refine ⟨h1 k, ?_, (Nat.choose_symm hk).symm⟩
  rw [h1, h1, Nat.choose_symm hk]
