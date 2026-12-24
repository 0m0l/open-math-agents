import Mathlib

namespace OMA.S_mo_85966

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (f : Polynomial (PadicInt p)) (x : PadicInt p) (n : ℕ)
      (hunit : IsUnit (f.derivative.eval x)),
      (p : PadicInt p) ^ n ∣ f.eval x →
      (p : PadicInt p) ^ (2 * n) ∣
        f.eval (x - f.eval x * ↑(hunit.unit⁻¹)) := by
  sorry

end OMA.S_mo_85966
