import Mathlib

/-!
Source: https://mathoverflow.net/questions/480042
Credit: @Kay0k1

Height one C2 periodic cochain model on integral coefficients with either character. Computes both positive-degree cycle and boundary conditions, not the BP comparison or completed coefficients.
-/

namespace OMA.S_mo_480042

theorem main :
  ∀ ε : ℤ, ε ^ 2 = 1 → ∀ x : ℤ,
    ((1 + ε) * x = 0 ∧ ¬ (ε - 1) ∣ x ↔ ε = -1 ∧ x % 2 = 1) ∧
    ((ε - 1) * x = 0 ∧ ¬ (1 + ε) ∣ x ↔ ε = 1 ∧ x % 2 = 1) := by
  sorry

end OMA.S_mo_480042
