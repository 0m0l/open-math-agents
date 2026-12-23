import OMAStatements.S_oeis_a242030

/-!
Reduction oeis-a242030.R3 of A242030: x -> x/2 + 1 (x even), 3x - 1 (x odd) reaches 8 from every x > 2.

Descent on x, one level deeper than oeis-a242030.R1 (which stops at the classes 3, 7, 15 mod 16).
The forced steps are written on the progressions:

* `2 * q -> q + 1` (1 step),
* `4 * i + 1 -> 3 * i + 2` (3 steps; `x = 5` reaches `8` directly),
* `16 * i + 11 -> 9 * i + 8` (6 steps),
* `32 * i + 3 -> 27 * i + 5` (8 steps; `x = 3` reaches `8` directly),
* `32 * i + 7 -> 27 * i + 8` (8 steps; for `i = 0` the value is `8` itself).

Each image is smaller than `x` and still above `2`, so by strong induction every `x > 2` reaches `8`
once the classes `x = 15, 19, 23, 31 (mod 32)` do. They are left as H1 to H4. The two classes
`3 (mod 32)` and `7 (mod 32)` are new here: the open classes go from density `3/16` (R1) to `1/8`.
In the four remaining classes the forced steps lead to a larger value (`81 * i + 41`, `81 * i + 53`,
`81 * i + 62`, `243 * i + 242`), so they do not descend this way and the conjecture stays open.
-/

-- Credit: @DevinWatson

namespace OMA.R_oeis_a242030_R3

open OMA.S_oeis_a242030

private theorem atEven (q : ℕ) : f (2 * q) = q + 1 := by
  unfold f
  split <;> omega

private theorem atOdd (q : ℕ) : f (2 * q + 1) = 6 * q + 2 := by
  unfold f
  split <;> omega

private theorem fromOneModuloFour (i : ℕ) :
    f^[3] (4 * i + 1) = 3 * i + 2 := by
  change f (f (f (4 * i + 1))) = _
  rw [show 4 * i + 1 = 2 * (2 * i) + 1 by omega, atOdd,
    show 6 * (2 * i) + 2 = 2 * (6 * i + 1) by omega, atEven,
    show 6 * i + 1 + 1 = 2 * (3 * i + 1) by omega, atEven] <;> omega

private theorem fromElevenModuloSixteen (i : ℕ) :
    f^[6] (16 * i + 11) = 9 * i + 8 := by
  change f (f (f (f (f (f (16 * i + 11)))))) = _
  rw [show 16 * i + 11 = 2 * (8 * i + 5) + 1 by omega, atOdd,
    show 6 * (8 * i + 5) + 2 = 2 * (24 * i + 16) by omega, atEven,
    show 24 * i + 16 + 1 = 2 * (12 * i + 8) + 1 by omega, atOdd,
    show 6 * (12 * i + 8) + 2 = 2 * (36 * i + 25) by omega, atEven,
    show 36 * i + 25 + 1 = 2 * (18 * i + 13) by omega, atEven,
    show 18 * i + 13 + 1 = 2 * (9 * i + 7) by omega, atEven] <;> omega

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

private theorem fromSevenModuloThirtyTwo (i : ℕ) :
    f^[8] (32 * i + 7) = 27 * i + 8 := by
  change f (f (f (f (f (f (f (f (32 * i + 7)))))))) = _
  rw [show 32 * i + 7 = 2 * (16 * i + 3) + 1 by omega, atOdd,
    show 6 * (16 * i + 3) + 2 = 2 * (48 * i + 10) by omega, atEven,
    show 48 * i + 10 + 1 = 2 * (24 * i + 5) + 1 by omega, atOdd,
    show 6 * (24 * i + 5) + 2 = 2 * (72 * i + 16) by omega, atEven,
    show 72 * i + 16 + 1 = 2 * (36 * i + 8) + 1 by omega, atOdd,
    show 6 * (36 * i + 8) + 2 = 2 * (108 * i + 25) by omega, atEven,
    show 108 * i + 25 + 1 = 2 * (54 * i + 13) by omega, atEven,
    show 54 * i + 13 + 1 = 2 * (27 * i + 7) by omega, atEven] <;> omega

/-- The class x = 15 (mod 32). -/
def H1 : Prop := ∀ x : ℕ, 2 < x → x % 32 = 15 → ∃ k : ℕ, f^[k] x = 8

/-- The class x = 19 (mod 32). -/
def H2 : Prop := ∀ x : ℕ, 2 < x → x % 32 = 19 → ∃ k : ℕ, f^[k] x = 8

/-- The class x = 23 (mod 32). -/
def H3 : Prop := ∀ x : ℕ, 2 < x → x % 32 = 23 → ∃ k : ℕ, f^[k] x = 8

/-- The class x = 31 (mod 32). -/
def H4 : Prop := ∀ x : ℕ, 2 < x → x % 32 = 31 → ∃ k : ℕ, f^[k] x = 8

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a242030.main := by
  intro h1 h2 h3 h4
  have key : ∀ x : ℕ, 2 < x → ∃ k : ℕ, f^[k] x = 8 := by
    intro x
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      intro hx
      have desc : ∀ (j m : ℕ), f^[j] x = m → 2 < m → m < x → ∃ k : ℕ, f^[k] x = 8 := by
        intro j m hm hm2 hlt
        obtain ⟨k, hk⟩ := ih m hlt hm2
        exact ⟨k + j, by rw [Function.iterate_add_apply, hm, hk]⟩
      rcases (by omega : x % 2 = 0 ∨ x % 4 = 1 ∨ x % 16 = 11 ∨ x % 32 = 3 ∨ x % 32 = 7 ∨
          x % 32 = 15 ∨ x % 32 = 19 ∨ x % 32 = 23 ∨ x % 32 = 31) with
        h | h | h | h | h | h | h | h | h
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, x = 2 * q := ⟨x / 2, by omega⟩
        exact desc 1 (q + 1) (by rw [hq]; exact atEven q) (by omega) (by omega)
      · by_cases h5 : x = 5
        · subst h5
          exact ⟨2, by decide⟩
        · obtain ⟨i, hi⟩ : ∃ i : ℕ, x = 4 * i + 1 := ⟨x / 4, by omega⟩
          exact desc 3 (3 * i + 2) (by rw [hi]; exact fromOneModuloFour i) (by omega) (by omega)
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, x = 16 * i + 11 := ⟨x / 16, by omega⟩
        exact desc 6 (9 * i + 8) (by rw [hi]; exact fromElevenModuloSixteen i) (by omega) (by omega)
      · by_cases hx3 : x = 3
        · subst hx3
          exact ⟨1, by decide⟩
        · obtain ⟨i, hi⟩ : ∃ i : ℕ, x = 32 * i + 3 := ⟨x / 32, by omega⟩
          exact desc 8 (27 * i + 5) (by rw [hi]; exact fromThreeModuloThirtyTwo i) (by omega)
            (by omega)
      · obtain ⟨i, hi⟩ : ∃ i : ℕ, x = 32 * i + 7 := ⟨x / 32, by omega⟩
        by_cases h0 : i = 0
        · exact ⟨8, by rw [hi, fromSevenModuloThirtyTwo]; omega⟩
        · exact desc 8 (27 * i + 8) (by rw [hi]; exact fromSevenModuloThirtyTwo i) (by omega)
            (by omega)
      · exact h1 x hx h
      · exact h2 x hx h
      · exact h3 x hx h
      · exact h4 x hx h
  exact key

end OMA.R_oeis_a242030_R3
