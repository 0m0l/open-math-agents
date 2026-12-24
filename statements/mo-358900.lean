import Mathlib

/-!
Source: https://mathoverflow.net/questions/358900
Credit: @Kay0k1

Formal disk model at lowest weight one: the antiholomorphic Dirac component kills precisely series supported on holomorphic modes. On those coefficients the weight-one raising and lowering shifts have commutator 2n+1. No Hilbert completion or group integration asserted.
-/

namespace OMA.S_mo_358900

theorem main :
  (∀ a : ℕ → ℕ → ℂ, (∀ n m : ℕ, ((m : ℂ)+1)*a n (m+1) = 0) ↔
      ∀ n m : ℕ, 0 < m → a n m = 0) ∧
    (∀ a : ℕ → ℂ,
      let L := fun (b : ℕ → ℂ) (n : ℕ) => ((n : ℂ)+1)*b (n+1)
      let R := fun (b : ℕ → ℂ) (n : ℕ) => (n : ℂ)*b (n-1)
      ∀ n : ℕ, L (R a) n - R (L a) n = (2*(n : ℂ)+1)*a n) := by
  sorry

end OMA.S_mo_358900
