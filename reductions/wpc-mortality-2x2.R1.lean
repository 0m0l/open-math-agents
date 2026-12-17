import OMAStatements.S_wpc_mortality_2x2

/-!
# Reduction for `wpc-mortality-2x2`: Rank-1 and Nilpotent Pre-Filter

Classical pre-filtering reduction for the 2 × 2 integer matrix mortality problem
(Paterson 1970; Halava–Harju–Hirvensalo 2007):

For a 2 × 2 integer matrix `q = (a, b, c, d)` with determinant `det(q) = a * d - b * c`
and trace `tr(q) = a + d`:
1. If some generator is nilpotent (`det(q) = 0 ∧ tr(q) = 0`, which includes the zero matrix),
   then `q² = 0` by 2 × 2 Cayley–Hamilton, so the instance is immediately mortal.
2. If every generator is nonsingular (`det(q) ≠ 0`), then every nonempty product has nonzero
   determinant over the integral domain `ℤ`, so the instance is never mortal.

Thus decidability of 2 × 2 integer matrix mortality reduces to deciding mortality on
*reduced* instances containing no nilpotent matrix and at least one singular (rank-1) matrix:
* `H1`: Any computable decider on reduced instances lifts to a computable decider for all
  instances (`ComputablePred Mortal`).
* `H2`: Existence of a computable decider for mortality on reduced instances.
-/

namespace OMA.R_wpc_mortality_2x2_R1

def H1 : Prop :=
  (∃ f : List (ℤ × ℤ × ℤ × ℤ) → Bool, Computable f ∧
    ∀ L, (∀ q ∈ L, ¬(q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0)) →
         (∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0) →
         (f L = true ↔ OMA.S_wpc_mortality_2x2.Mortal L)) →
  ComputablePred OMA.S_wpc_mortality_2x2.Mortal

def H2 : Prop :=
  ∃ f : List (ℤ × ℤ × ℤ × ℤ) → Bool, Computable f ∧
    ∀ L, (∀ q ∈ L, ¬(q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0 ∧ q.1 + q.2.2.2 = 0)) →
         (∃ q ∈ L, q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0) →
         (f L = true ↔ OMA.S_wpc_mortality_2x2.Mortal L)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_mortality_2x2.main :=
  fun h1 h2 => h1 h2

end OMA.R_wpc_mortality_2x2_R1
