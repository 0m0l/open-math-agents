import OMAReductions.R_oeis_a401119_R1

/-!
# Reduction of `oeis-a401119.R1.H2`

For `n ≥ 12` with `n ≡ 4 (mod 8)` (so `n = 4k` with `k ≥ 3` odd), `H2` asserts `a n = 3`.
This splits naturally into two mathematically distinct halves:

1. **Lower bound (`3 ≤ a n`):** Known constructions give at least three distinct cyclotomic
   orbits of differentially 4-uniform power permutations over `GF(2^n)`:
   - the inverse exponent `2^n - 2`,
   - the Bracken-Leander exponent `2^(2k) + 2^k + 1`, and
   - its modular inverse `(2^(2k) + 2^k + 1)⁻¹ mod (2^n - 1)`.
2. **Upper bound (`a n ≤ 3`):** The open classification claim that no fourth cyclotomic orbit
   of differentially 4-uniform power permutations exists for `n ≡ 4 (mod 8)`, `n ≥ 12`.
-/

namespace OMA.R_oeis_a401119_R1_H2_R1

open OMA.S_oeis_a401119

/-- Known lower bound: at least 3 distinct cyclotomic orbits (inverse, Bracken-Leander, and its inverse). -/
def H1 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → n % 8 = 4 → 3 ≤ a n

/-- Open upper bound: no 4th cyclotomic orbit of differentially 4-uniform power permutations exists. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → Even n → n % 8 = 4 → a n ≤ 3

theorem main : H1 → H2 → OMA.R_oeis_a401119_R1.H2 := by
  intro h1 h2 n hn heven hmod
  exact Nat.le_antisymm (h2 n hn heven hmod) (h1 n hn heven hmod)

end OMA.R_oeis_a401119_R1_H2_R1
