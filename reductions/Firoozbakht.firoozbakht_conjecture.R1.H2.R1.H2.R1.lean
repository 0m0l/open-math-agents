import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1
import Mathlib

/-!
# Step `Firoozbakht…R1.H2.R1.H2.R1`: split off the boundary index `n = 50`

`H2` of that reduction is Firoozbakht's inequality between consecutive primes:

    ∀ n, 50 ≤ n → (p_{n+1}) ^ (n + 1) < (p_n) ^ (n + 2)

where `p_n = Nat.nth Nat.Prime n`. The hypothesis `50 ≤ n` makes `n = 50` the smallest admissible index, so the split is
by `n = 50` versus `50 < n`:

* `H1` — `n = 50`: a **single concrete comparison** between `p₅₁ ^ 51` and `p₅₀ ^ 52`, i.e. `233^51 < 229^52`. Both sides
  are specific integers, so the claim is a finite computation — large numbers, but no uniformity in `n`.
* `H2` — `50 < n`: the general range, where the inequality must hold for every admissible index and the asymptotic
  behaviour of `p_{n+1}/p_n` under the exponents `n+1` and `n+2` is what matters.

`n = 50` is the boundary of the admissible set, the one index a uniform-in-`n` argument need not cover. The conclusion is
a single inequality with no existential, so the glue is a plain `by_cases`.

**Rules checked before writing:** parent declares `namespace OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1` and its
`main` concludes a named reduction namespace; no `open` line is needed for the names used here (`Nat.nth` is fully
qualified); both branches inhabited (`n = 50` and `n = 51`) (round 506/620); the axis is decidable and involves no
witness (round 509); no existential constant (round 582/594); no `let` (round 486); neither branch is an identity
(round 638).

Family chosen for having **two** clean hypotheses, so a second round can follow warm; addressability left to
`oma.sh check` per rounds 651–652.
-/

-- Reduction Firoozbakht.firoozbakht_conjecture.R1.H2.R1.H2.R1 of step
-- Firoozbakht.firoozbakht_conjecture.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1_H2_R1

/-- The boundary index `n = 50`. -/
def H1 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n = 50 →
    (Nat.nth Nat.Prime (n + 1)) ^ (n + 1) < (Nat.nth Nat.Prime n) ^ (n + 2)

/-- The general range `50 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n ≠ 50 →
    (Nat.nth Nat.Prime (n + 1)) ^ (n + 1) < (Nat.nth Nat.Prime n) ^ (n + 2)

theorem main : H1 → H2 → OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n = 50
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_Firoozbakht_firoozbakht_conjecture_R1_H2_R1_H2_R1
