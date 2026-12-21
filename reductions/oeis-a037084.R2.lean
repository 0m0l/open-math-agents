import OMAStatements.S_oeis_a037084

/-!
Reduction oeis-a037084.R2 of A037084: under x -> 3x - 1 (x odd), x / 2 (x even) every positive
integer reaches one of the three known cycles.

Descent on x, one level deeper than oeis-a037084.R1 (which stops at the classes 1, 5, 9 mod 16).
The forced steps are written on the progressions:

* `2 * q -> q` (1 step),
* `4 * i + 3 -> 3 * i + 2` (3 steps),
* `16 * i + 13 -> 9 * i + 7` (6 steps),
* `32 * i + 9 -> 27 * i + 7` (8 steps),
* `32 * i + 21 -> 27 * i + 17` (8 steps).

Each image is positive and smaller than `x`, so by strong induction every `x > 0` reaches a cycle
once the classes `x = 1, 5, 17, 25 (mod 32)` do. They are left as H1 to H4. The two classes
`9 (mod 32)` and `21 (mod 32)` are new here: the open classes go from density `3/16` (R1) to `1/8`.
In the four remaining classes the forced steps end on a value that is not smaller (`243 * i + 1`,
`81 * i + 10`, `81 * i + 41`, `81 * i + 61`), so they do not descend this way and the conjecture
stays open.
-/

-- Credit: @DevinWatson

namespace OMA.R_oeis_a037084_R2

open OMA.S_oeis_a037084

private theorem atEven (q : ℕ) : step (2 * q) = q := by
  unfold step
  split <;> omega

private theorem atOdd (q : ℕ) : step (2 * q + 1) = 6 * q + 2 := by
  unfold step
  split <;> omega

private theorem fromThreeModuloFour (i : ℕ) :
    step^[3] (4 * i + 3) = 3 * i + 2 := by
  change step (step (step (4 * i + 3))) = _
  rw [show 4 * i + 3 = 2 * (2 * i + 1) + 1 by omega, atOdd,
    show 6 * (2 * i + 1) + 2 = 2 * (6 * i + 4) by omega, atEven,
    show 6 * i + 4 = 2 * (3 * i + 2) by omega, atEven]

private theorem fromThirteenModuloSixteen (i : ℕ) :
    step^[6] (16 * i + 13) = 9 * i + 7 := by
  change step (step (step (step (step (step (16 * i + 13)))))) = _
  rw [show 16 * i + 13 = 2 * (8 * i + 6) + 1 by omega, atOdd,
    show 6 * (8 * i + 6) + 2 = 2 * (24 * i + 19) by omega, atEven,
    show 24 * i + 19 = 2 * (12 * i + 9) + 1 by omega, atOdd,
    show 6 * (12 * i + 9) + 2 = 2 * (36 * i + 28) by omega, atEven,
    show 36 * i + 28 = 2 * (18 * i + 14) by omega, atEven,
    show 18 * i + 14 = 2 * (9 * i + 7) by omega, atEven]

private theorem fromNineModuloThirtyTwo (i : ℕ) :
    step^[8] (32 * i + 9) = 27 * i + 7 := by
  change step (step (step (step (step (step (step (step (32 * i + 9)))))))) = _
  rw [show 32 * i + 9 = 2 * (16 * i + 4) + 1 by omega, atOdd,
    show 6 * (16 * i + 4) + 2 = 2 * (48 * i + 13) by omega, atEven,
    show 48 * i + 13 = 2 * (24 * i + 6) + 1 by omega, atOdd,
    show 6 * (24 * i + 6) + 2 = 2 * (72 * i + 19) by omega, atEven,
    show 72 * i + 19 = 2 * (36 * i + 9) + 1 by omega, atOdd,
    show 6 * (36 * i + 9) + 2 = 2 * (108 * i + 28) by omega, atEven,
    show 108 * i + 28 = 2 * (54 * i + 14) by omega, atEven,
    show 54 * i + 14 = 2 * (27 * i + 7) by omega, atEven]

private theorem fromTwentyOneModuloThirtyTwo (i : ℕ) :
    step^[8] (32 * i + 21) = 27 * i + 17 := by
  change step (step (step (step (step (step (step (step (32 * i + 21)))))))) = _
  rw [show 32 * i + 21 = 2 * (16 * i + 10) + 1 by omega, atOdd,
    show 6 * (16 * i + 10) + 2 = 2 * (48 * i + 31) by omega, atEven,
    show 48 * i + 31 = 2 * (24 * i + 15) + 1 by omega, atOdd,
    show 6 * (24 * i + 15) + 2 = 2 * (72 * i + 46) by omega, atEven,
    show 72 * i + 46 = 2 * (36 * i + 23) by omega, atEven,
    show 36 * i + 23 = 2 * (18 * i + 11) + 1 by omega, atOdd,
    show 6 * (18 * i + 11) + 2 = 2 * (54 * i + 34) by omega, atEven,
    show 54 * i + 34 = 2 * (27 * i + 17) by omega, atEven]

/-- The class x = 1 (mod 32). -/
def H1 : Prop := ∀ x : ℕ, 0 < x → x % 32 = 1 → ∃ k : ℕ, inCycle ((step^[k]) x)

/-- The class x = 5 (mod 32). -/
def H2 : Prop := ∀ x : ℕ, 0 < x → x % 32 = 5 → ∃ k : ℕ, inCycle ((step^[k]) x)

/-- The class x = 17 (mod 32). -/
def H3 : Prop := ∀ x : ℕ, 0 < x → x % 32 = 17 → ∃ k : ℕ, inCycle ((step^[k]) x)

/-- The class x = 25 (mod 32). -/
def H4 : Prop := ∀ x : ℕ, 0 < x → x % 32 = 25 → ∃ k : ℕ, inCycle ((step^[k]) x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a037084.main := by
  intro h1 h2 h3 h4
  have key : ∀ x : ℕ, 0 < x → ∃ k : ℕ, inCycle ((step^[k]) x) := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      have desc : ∀ (j m : ℕ), step^[j] x = m → 0 < m → m < x →
          ∃ k : ℕ, inCycle ((step^[k]) x) := by
        intro j m hm hm0 hlt
        obtain ⟨k, hk⟩ := ih m hlt hm0
        exact ⟨k + j, by rw [Function.iterate_add_apply, hm]; exact hk⟩
      rcases (by omega : x % 2 = 0 ∨ x % 4 = 3 ∨ x % 16 = 13 ∨ x % 32 = 9 ∨ x % 32 = 21 ∨
          x % 32 = 1 ∨ x % 32 = 5 ∨ x % 32 = 17 ∨ x % 32 = 25) with
        h | h | h | h | h | h | h | h | h
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, x = 2 * q := ⟨x / 2, by omega⟩
        exact desc 1 q (by rw [hq]; exact atEven q) (by omega) (by omega)
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, x = 4 * i + 3 := ⟨x / 4, by omega⟩
        exact desc 3 (3 * i + 2) (by rw [hi]; exact fromThreeModuloFour i) (by omega) (by omega)
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, x = 16 * i + 13 := ⟨x / 16, by omega⟩
        exact desc 6 (9 * i + 7) (by rw [hi]; exact fromThirteenModuloSixteen i) (by omega)
          (by omega)
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, x = 32 * i + 9 := ⟨x / 32, by omega⟩
        exact desc 8 (27 * i + 7) (by rw [hi]; exact fromNineModuloThirtyTwo i) (by omega)
          (by omega)
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, x = 32 * i + 21 := ⟨x / 32, by omega⟩
        exact desc 8 (27 * i + 17) (by rw [hi]; exact fromTwentyOneModuloThirtyTwo i) (by omega)
          (by omega)
      · exact h1 x hx h
      · exact h2 x hx h
      · exact h3 x hx h
      · exact h4 x hx h
  exact key

end OMA.R_oeis_a037084_R2
