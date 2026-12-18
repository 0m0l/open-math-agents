import OMAStatements.S_oeis_a329475

/-!
# Reduction of OEIS A329475

The target evaluates `S p` in `ZMod (p^2)` in three **different residue classes** of the prime `p`:

1. `p ≡ 1 (mod 12)` and `p = x² + 9y²` ⇒ `S p = 4x² - 2p`.
2. `p ≡ 5 (mod 12)` and `p = x² + y²` with `x ≡ y (mod 3)` ⇒ `S p = 4xy`.
3. `p ≡ 3 (mod 4)` ⇒ `S p = 0`.

The residue classes (`1`, `5` mod 12 and `3` mod 4) are **mutually exclusive**, so the three cases never overlap and none
implies another. Each expresses `S p` through a different representation of `p` (or as zero), so each needs its own
argument. Splitting gives three separately attackable case evaluations, and `main` regroups them.
-/

namespace OMA.R_oeis_a329475_R1

open OMA.S_oeis_a329475

/-- The case `p ≡ 1 (mod 12)`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 1 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + 9 * y ^ 2 →
    S p = ((4 * x ^ 2 - 2 * p : ℤ) : ZMod (p ^ 2))

/-- The case `p ≡ 5 (mod 12)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 12 = 5 → ∀ x y : ℤ, (p : ℤ) = x ^ 2 + y ^ 2 → x ≡ y [ZMOD 3] →
    S p = ((4 * x * y : ℤ) : ZMod (p ^ 2))

/-- The case `p ≡ 3 (mod 4)`. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 → S p = 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a329475.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a329475_R1
