import Mathlib

/-!
# Are there exactly two binary 8-deck collisions at length 67?

Source: https://github.com/mrt150683-lgtm/math/blob/main/binary-word-reconstruction/Phase%202%20-%208-decks/README.md
(the Phase 2 question; its Lean target is `SevenDeck.Exhaustive 8 67 SevenDeck.eightPairs` in
`Phase 1 - 7-decks/lean/DeckThresholds.lean` of the same repository)

For a binary word `w` of length 67, its 8-deck is given by the numbers `D_w(p)`, one for each of
the 256 binary words `p` of length eight: `D_w(p)` counts the choices of eight strictly increasing
positions of `w` that spell `p` (gaps are allowed). A collision is an unordered pair of distinct
words with the same 8-deck. Write `c(w)` for the bitwise complement of `w`, and let

- `u = 1001110110010111010011101010011101011100101011100101110100110111001`
- `v = 0111010100111011010011011100101011101010011101100101101110010101110`

Prove or disprove that the only collisions at length 67 are `{u, v}` and `{c(u), c(v)}`: must
every pair of distinct 67-bit words `x, y` with `D_x(p) = D_y(p)` for all 256 patterns `p` be one
of these two pairs, up to swapping the words? (Both pairs are collisions, checked in Lean in the
source's `Eight.lean`; two computer searches found no other pair at length 67.)

Conventions:
- The yes/no question is stated in the positive form the source asks to prove: every collision
  at length 67 is `{u, v}` or `{c(u), c(v)}`. As in the source's target
  `Exhaustive 8 67 eightPairs`, the already verified converse (both pairs are collisions) is not
  part of `main`.
- A binary word of length `n` is `w : Fin n → Bool`: position `i` (counted from 0, left to right)
  holds `w i`, with `true` for 1 and `false` for 0. The patterns are `p : Fin 8 → Bool`, exactly
  the 256 binary words of length eight.
- `deck w p` is `D_w(p)`: the number (`Set.ncard`) of strictly increasing maps
  `f : Fin 8 → Fin 67` (`StrictMono f`, the positions `f 0 < f 1 < ... < f 7`) along which `w`
  spells `p`, that is `w (f i) = p i` for every `i`. The set lies in a finite type, so `Set.ncard`
  is its actual size.
- `u` and `v` are written as binary literals with the same 67 digits as the source (the leading
  0 of `v` included); `word67 N` puts bit `66 - i` of `N` (`Nat.testBit`) at position `i`, so the
  leftmost digit is position 0.
- `c w` is the bitwise complement `fun i => !w i`.
- Distinctness is `x ≠ y`. The unordered pair `{x, y}` being `{u, v}` or `{c(u), c(v)}` is
  spelled out as the four ordered cases `(x, y) = (u, v), (v, u), (c u, c v), (c v, c u)`.

Not stated here: the consequence that 67 is the shortest 8-deck collision length (OEIS A335892),
which the source derives from this statement.

Credit: @cenyejinxi
-/

namespace OMA.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063

/-- `deck w p` is `D_w(p)`: the number of choices of `k` strictly increasing positions of the
binary word `w : Fin n → Bool` that spell the pattern `p : Fin k → Bool`. -/
noncomputable def deck {n k : ℕ} (w : Fin n → Bool) (p : Fin k → Bool) : ℕ :=
  Set.ncard {f : Fin k → Fin n | StrictMono f ∧ ∀ i, w (f i) = p i}

/-- The 67-bit word whose bits, read left to right, are the 67 binary digits of `N` (leading
zeros included): position `i` holds bit `66 - i` of `N`, `true` standing for 1. -/
def word67 (N : ℕ) : Fin 67 → Bool := fun i => N.testBit (66 - (i : ℕ))

/-- `u = 1001110110010111010011101010011101011100101011100101110100110111001`. -/
def u : Fin 67 → Bool :=
  word67 0b1001110110010111010011101010011101011100101011100101110100110111001

/-- `v = 0111010100111011010011011100101011101010011101100101101110010101110`. -/
def v : Fin 67 → Bool :=
  word67 0b0111010100111011010011011100101011101010011101100101101110010101110

/-- `c w` is the bitwise complement `c(w)` of the binary word `w`. -/
def c {n : ℕ} (w : Fin n → Bool) : Fin n → Bool := fun i => !w i

theorem main :
    ∀ x y : Fin 67 → Bool, x ≠ y → (∀ p : Fin 8 → Bool, deck x p = deck y p) →
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) ∨ (x = c u ∧ y = c v) ∨ (x = c v ∧ y = c u) := by
  sorry

end OMA.S_are_there_exactly_two_binary_8_deck_collisions_at_length_67_p_0063
