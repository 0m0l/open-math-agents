import OMAStatements.S_oeis_a179967
import Mathlib

/-!
# A179967: a finite verified range and the open general case

The conjecture has two parts: the closed form for `a n` when `5 < n`, and the
rational generating function with cleared denominator.

This reduction splits the closed form into

* `H1`, the finite range `5 < n <= 25`, which is a concrete computation of the
  permutation count `a n` and of the closed form on finitely many indices;
* `H2`, the genuinely open general case `25 < n`, together with the generating
  function identity.

The two hypotheses are exhaustive for the first conjunct: `main` is only the
case distinction `n <= 25` versus `25 < n`.
-/

namespace OMA.R_oeis_a179967_R1

open OMA.S_oeis_a179967 PowerSeries

/-- The finite range of indices `5 < n <= 25`, to be settled by exact
computation of `a n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 25 →
    (a n : ℚ) = (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
      - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n - 105 / 8192 * 8 ^ n

/-- The open general case `25 < n`, together with the generating function. -/
def H2 : Prop :=
  (∀ n : ℕ, 25 < n →
    (a n : ℚ) = (154924827300000 * (n : ℚ) + 5704752193340625) / 31250000000 * 20 ^ n
      - 3073238635 / 354294 * 18 ^ n - 13406475 / 235298 * 14 ^ n - 105 / 8192 * 8 ^ n) ∧
  PowerSeries.mk (fun n => (a n : ℚ)) *
      ((1 - 8 * X) * (1 - 14 * X) * (1 - 18 * X) * (1 - 20 * X) ^ 2) =
    (362880 - 23733610 * X + 574782136 * X ^ 2 - 6066574082 * X ^ 3
      + 23063767496 * X ^ 4 + 1306804904 * X ^ 5 + 19195078240 * X ^ 6
      + 99691196928 * X ^ 7 + 5798373293056 * X ^ 8 + 140546260769280 * X ^ 9
      - 1838864889858048 * X ^ 10 : PowerSeries ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179967.main := by
  rintro h1 ⟨h2, hg⟩
  refine ⟨?_, hg⟩
  intro n hn
  by_cases h : n ≤ 25
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a179967_R1
