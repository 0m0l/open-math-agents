import OMAStatements.S_oeis_a365215
import Mathlib

/-!
# Splitting the conjectured continuation of A365215

`ones k` counts the ones in the binary expansion of `3 ^ k`. The entry
conjectures that for `n = 23, ..., 50` the largest such `k` is the listed
value, with `-1` meaning that no `k` at all has `ones k = n`.

The reduction separates the two logically different obligations: the six
nonexistence claims (`H1`) and the extremal attainments for the remaining
twenty-two values (`H2`). Each is a part of the open conjecture; the
nonexistence side is the one requiring an exhaustive search over `k`.

Credit: Sudharsan Rajendiran
-/

namespace OMA.R_oeis_a365215_R1

open OMA.S_oeis_a365215

/-- Every value listed as `-1` is genuinely absent from the image of `ones`. -/
def H1 : Prop :=
  ∀ i : ℕ, i < 28 → L.getD i 0 = -1 → ∀ k : ℕ, ones k ≠ 23 + i

/-- Every nonnegative listed value is the greatest `k` with that many ones. -/
def H2 : Prop :=
  ∀ i : ℕ, i < 28 → 0 ≤ L.getD i 0 →
    IsGreatest {k : ℕ | ones k = 23 + i} (L.getD i 0).toNat

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365215.main := by
  intro h1 h2 i hi
  exact ⟨h1 i hi, h2 i hi⟩

end OMA.R_oeis_a365215_R1
