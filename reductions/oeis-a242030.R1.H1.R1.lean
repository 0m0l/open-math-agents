import OMAReductions.R_oeis_a242030_R1

/-!
# Split of step `oeis-a242030.R1.H1` (A242030, starting values `x ≡ 3 (mod 16)`)

The parent step asks that every `x ≡ 3 (mod 16)` reaches `8` under `x -> x / 2 + 1` (`x` even),
`x -> 3 * x - 1` (`x` odd). Write `x = 16 * j + 3`. The first seven steps are forced:

`16 * j + 3 -> 48 * j + 8 -> 24 * j + 5 -> 72 * j + 14 -> 36 * j + 8 -> 18 * j + 5 -> 54 * j + 14
-> 27 * j + 8`.

* If `j = 2 * i` is even (`x = 32 * i + 3`), the value `54 * i + 8` is even and one more forced
  step gives `27 * i + 5`.
* If `j = 2 * i + 1` is odd (`x = 32 * i + 19`), the value `54 * i + 35` is odd and two more
  forced steps give `162 * i + 104 -> 81 * i + 53`.

So the class `x ≡ 3 (mod 16)` (density `1/16`) follows from the two classes `x ≡ 5 (mod 27)` and
`x ≡ 53 (mod 81)` (total density `4/81`). Both hypotheses are instances of the root conjecture.
No descent is claimed: `81 * i + 53` is larger than `32 * i + 19`.
-/

-- Credit: @DevinWatson

namespace OMA.R_oeis_a242030_R1_H1_R1

open OMA.S_oeis_a242030

private theorem atEven (q : ℕ) : f (2 * q) = q + 1 := by
  unfold f
  split <;> omega

private theorem atOdd (q : ℕ) : f (2 * q + 1) = 6 * q + 2 := by
  unfold f
  split <;> omega

private theorem fromThreeModuloThirtyTwo (i : ℕ) :
    f^[8] (32 * i + 3) = 27 * i + 5 := by
  change f (f (f (f (f (f (f (f (32 * i + 3)))))))) = _
  rw [show 32 * i + 3 = 2 * (16 * i + 1) + 1 by omega, atOdd,
    show 6 * (16 * i + 1) + 2 = 2 * (48 * i + 4) by omega, atEven,
    show 48 * i + 4 + 1 = 2 * (24 * i + 2) + 1 by omega, atOdd,
    show 6 * (24 * i + 2) + 2 = 2 * (72 * i + 7) by omega, atEven,
    show 72 * i + 7 + 1 = 2 * (36 * i + 4) by omega, atEven,
    show 36 * i + 4 + 1 = 2 * (18 * i + 2) + 1 by omega, atOdd,
    show 6 * (18 * i + 2) + 2 = 2 * (54 * i + 7) by omega, atEven,
    show 54 * i + 7 + 1 = 2 * (27 * i + 4) by omega, atEven] <;> omega

private theorem fromNineteenModuloThirtyTwo (i : ℕ) :
    f^[9] (32 * i + 19) = 81 * i + 53 := by
  change f (f (f (f (f (f (f (f (f (32 * i + 19))))))))) = _
  rw [show 32 * i + 19 = 2 * (16 * i + 9) + 1 by omega, atOdd,
    show 6 * (16 * i + 9) + 2 = 2 * (48 * i + 28) by omega, atEven,
    show 48 * i + 28 + 1 = 2 * (24 * i + 14) + 1 by omega, atOdd,
    show 6 * (24 * i + 14) + 2 = 2 * (72 * i + 43) by omega, atEven,
    show 72 * i + 43 + 1 = 2 * (36 * i + 22) by omega, atEven,
    show 36 * i + 22 + 1 = 2 * (18 * i + 11) + 1 by omega, atOdd,
    show 6 * (18 * i + 11) + 2 = 2 * (54 * i + 34) by omega, atEven,
    show 54 * i + 34 + 1 = 2 * (27 * i + 17) + 1 by omega, atOdd,
    show 6 * (27 * i + 17) + 2 = 2 * (81 * i + 52) by omega, atEven] <;> omega

/-- The class `x ≡ 5 (mod 27)`: the images of `x ≡ 3 (mod 32)`. -/
def H1 : Prop := ∀ i : ℕ, ∃ t : ℕ, f^[t] (27 * i + 5) = 8

/-- The class `x ≡ 53 (mod 81)`: the images of `x ≡ 19 (mod 32)`. -/
def H2 : Prop := ∀ i : ℕ, ∃ t : ℕ, f^[t] (81 * i + 53) = 8

theorem main : H1 → H2 → OMA.R_oeis_a242030_R1.H1 := by
  intro hLow hHigh x _ hx
  by_cases hc : x % 32 = 3
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, x = 32 * i + 3 := ⟨x / 32, by omega⟩
    obtain ⟨t, ht⟩ := hLow i
    exact ⟨t + 8, by rw [Function.iterate_add_apply, fromThreeModuloThirtyTwo, ht]⟩
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, x = 32 * i + 19 := ⟨x / 32, by omega⟩
    obtain ⟨t, ht⟩ := hHigh i
    exact ⟨t + 9, by rw [Function.iterate_add_apply, fromNineteenModuloThirtyTwo, ht]⟩

end OMA.R_oeis_a242030_R1_H1_R1
