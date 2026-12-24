import Mathlib

/-!
Source: https://mathoverflow.net/questions/328742
Credit: @Kay0k1

Integral coordinates with a supplied integral cup pairing matrix: exact finite precision evaluation for every modulus, and integer uniqueness with a strict half-modulus height bound. Does not compute specialization maps or establish rationality for unknown classes.
-/

namespace OMA.S_mo_328742

theorem main :
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℤ),
    let I := ∑ i, ∑ j, x i * A i j * y j
    (I : ZMod m) = ∑ i, ∑ j, (x i : ZMod m) * (A i j : ZMod m) * (y j : ZMod m) ∧
    ∀ b : ℤ, 2*|I| < (m : ℤ) → 2*|b| < (m : ℤ) → (m : ℤ) ∣ I-b → I = b := by
  sorry

end OMA.S_mo_328742
