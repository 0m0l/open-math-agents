import Mathlib

/-!
# Which cyclotomic fields ℚ(μ_{ℓ^n}) are quadratic

Source: https://mathoverflow.net/questions/508813, question body (the question has no answer).
Asking why ℤ_ℓ-extensions are mostly computed for ℓ = 2, 3, the asker suggests as a reason that
"only ℓ = 2, 3 makes the splitting field of X^{ℓ^n} - 1 becomes an imaginary quadratic field
for proper n". That arithmetic remark is stated here.

Conventions: the splitting field of X^{ℓ^n} - 1 over ℚ is the cyclotomic field
CyclotomicField (ℓ^n) ℚ, and "quadratic" means degree 2 over ℚ. Stated: for a prime ℓ and
n ≥ 1, this field has degree 2 exactly when ℓ^n = 3 or ℓ^n = 4; consequently some n ≥ 1 gives a
quadratic field exactly when ℓ = 2 or ℓ = 3. "Imaginary" is not formalized: a quadratic
cyclotomic field ℚ(μ_3) or ℚ(μ_4) is automatically imaginary.

Credit: @yhay81

Not stated: the question itself (why Iwasawa invariants are mostly computed for ℓ = 2, 3).
-/

namespace OMA.S_mo_508813

theorem main :
    (∀ ℓ n : ℕ, ℓ.Prime → 1 ≤ n →
      (Module.finrank ℚ (CyclotomicField (ℓ ^ n) ℚ) = 2 ↔ (ℓ ^ n = 3 ∨ ℓ ^ n = 4))) ∧
    (∀ ℓ : ℕ, ℓ.Prime →
      ((∃ n : ℕ, 1 ≤ n ∧ Module.finrank ℚ (CyclotomicField (ℓ ^ n) ℚ) = 2) ↔ (ℓ = 2 ∨ ℓ = 3))) := by
  sorry

end OMA.S_mo_508813
