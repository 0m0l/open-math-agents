import Mathlib

/-!
Source: https://mathoverflow.net/questions/71335
Credit: @Kay0k1

Ordinary derived tensor model for the broader connectivity question, not motivic Tate twists. The degree minus one kernel in the two-term free resolution of Z/n tensored with Z/m is nonzero exactly when the moduli are not coprime. Residue representatives are natural numbers.
-/

namespace OMA.S_mo_71335

theorem main :
  ∀ m n : ℕ, 0 < m → 0 < n →
    ((∃ x : ℕ, 0 < x ∧ x < m ∧ m ∣ n*x) ↔ ¬ Nat.Coprime m n) := by
  sorry

end OMA.S_mo_71335
