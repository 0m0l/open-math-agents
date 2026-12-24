import Mathlib

/-!
Source: https://mathoverflow.net/questions/392638
Credit: @Kay0k1

Integral cochain model for the crystalline torsion obstruction: with p-injective next term, absence of p-torsion in cohomology is equivalent to saturation of incoming boundaries. Applied to a diagonal two-term complex over the integers this detects torsion at every prime dividing a nonzero diagonal entry. No arithmetic family is constructed.
-/

namespace OMA.S_mo_392638

theorem main :
  ∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (d : A →+ B) (e : B →+ C) (p : ℕ), (∀ a, e (d a) = 0) →
    (∀ c : C, p • c = 0 → c = 0) →
    ((∀ b, e b = 0 → (∃ a, d a = p • b) → ∃ a, d a = b) ↔
      (∀ b, (∃ a, d a = p • b) → ∃ a, d a = b)) ∧
    (∀ k : ℤ, k ≠ 0 → (p : ℤ) ∣ k → 1 < p →
      ∃ b : ℤ, (∃ a : ℤ, k*a = p • b) ∧ ¬ ∃ a : ℤ, k*a = b) := by
  sorry

end OMA.S_mo_392638
