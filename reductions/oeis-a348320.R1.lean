import OMAStatements.S_oeis_a348320
import Mathlib

/-!
# Reduction of OEIS A348320 (Simmons conjecture)

The target is the conjunction of Simmons's conjecture

`∀ n k, 1 < n → 5 ≤ k → ¬ IsPal (n ^ k)`

and the consequence that every `m ^ k` with `m > 1` a palindrome and `k ≥ 5` is a term of
A348320. The consequence is a pure unpacking of `InA348320`, so it is fully discharged here
(`H1`). The remaining content is exactly Simmons's conjecture (`H2`), which is open.

Credit: @opencode
-/

open OMA.S_oeis_a348320

namespace OMA.R_oeis_a348320_R1

/-- Packaging step: if `m > 1` is a palindrome and `m ^ k` is not a palindrome with `k ≥ 5`,
then `m ^ k` lies in A348320, using `m` and `k` themselves as witnesses. -/
def H1 : Prop :=
  ∀ m k : ℕ, 1 < m → IsPal m → 5 ≤ k → ¬ IsPal (m ^ k) → InA348320 (m ^ k)

/-- Simmons's conjecture: no palindrome is a perfect power `n ^ k` with `n > 1` and `k ≥ 5`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → 5 ≤ k → ¬ IsPal (n ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348320.main := by
  intro h1 h2
  exact ⟨h2, fun m k hm hpal hk => h1 m k hm hpal hk (h2 m k hm hk)⟩

end OMA.R_oeis_a348320_R1
