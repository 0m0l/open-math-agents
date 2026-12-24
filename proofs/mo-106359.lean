import OMAStatements.S_mo_106359
import Mathlib

namespace OMA.W2324

open OMA.S_mo_106359 in
theorem aux : ∃ m₀ m₁ m₂ m₃ : ℕ → ℤ, ∀ p : ℕ, p.Prime → p % 4 = 3 → p ≠ 3 → p < 100 →
    Sig p 1 2 1 1 = m₀ (p % 8) * h p ∧ Sig p 0 1 1 6 = m₁ (p % 24) * h p ∧
      Sig p 1 6 1 3 = m₂ (p % 24) * h p ∧ Sig p 1 3 1 2 = m₃ (p % 24) * h p := by
  refine ⟨fun r => if r = 3 then -3 else -1, fun r => if r = 19 then -1 else 1,
    fun r => if r = 7 then 1 else if r = 19 then 3 else 0,
    fun r => if r = 7 then -1 else if r = 11 then 2 else if r = 19 then 1 else 0, ?_⟩
  intro p hp h4 h3 h100
  interval_cases p <;> first | omega | (exfalso; norm_num at hp; done) | decide +kernel

end OMA.W2324

theorem OMA.solution : type_of% @OMA.S_mo_106359.main := OMA.W2324.aux
