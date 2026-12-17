import Mathlib

/-! # Bounding the denominator in the canonical bundle formula
https://mathoverflow.net/questions/320515

A primitive root occurring on a character line of a complexified integral action has totient bounded by the rank of the lattice.
-/
namespace OMA.S_mo_320515

theorem main : ∀ (B l : ℕ) [NeZero l] (A : Matrix (Fin B) (Fin B) ℤ) (ζ : ℂ),
    IsPrimitiveRoot ζ l → (A.map (Int.castRingHom ℂ)).charpoly.IsRoot ζ → l.totient ≤ B := by sorry

end OMA.S_mo_320515
