import OMAStatements.S_oeis_a145040
import Mathlib

/-!
# A145040: the two directions of Wang's criterion

The target is an equivalence between membership in A145040 and the congruence
`5 ^ (2 ^ (n - 1) - 1) ≡ 1 (mod 2 ^ n - 1)`. The two directions are of very different strength, so
they are separated here.

`H1` is the direction the OEIS comment proves: for a term `n` the Mersenne number `2 ^ n - 1` is a
prime congruent to `31` mod `120`, so `5` is a quadratic residue mod it and Euler's criterion turns
the exponent `(2 ^ n - 1 - 1) / 2 = 2 ^ (n - 1) - 1` into the symbol `(5 / (2 ^ n - 1))`, which is
`(2 ^ n - 1 / 5) = 1` by quadratic reciprocity. This direction is provable from Mathlib alone.

`H2` is the converse and is the actual conjectural content: it says that a single Fermat-type
congruence to the base `5` recognises the terms, which no known primality criterion gives.
-/

namespace OMA.R_oeis_a145040_R1

open OMA.S_oeis_a145040

/-- The provable half of Wang's criterion: every term of A145040 satisfies the congruence. -/
def H1 : Prop :=
  ∀ n : ℕ, InSeq n → 5 ^ M (n - 1) ≡ 1 [MOD M n]

/-- The conjectural half: the congruence for `n > 1` forces `n` to be a term of A145040. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 5 ^ M (n - 1) ≡ 1 [MOD M n] → InSeq n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a145040.main := by
  intro h1 h2 n hn
  exact ⟨fun h => h1 n h, fun h => h2 n hn h⟩

end OMA.R_oeis_a145040_R1
