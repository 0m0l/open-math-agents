import Mathlib

/-!
# Can the first row of a classical Laver table have least period 32? (No large cardinal hypotheses)

Source: https://mathoverflow.net/questions/518290/does-any-classical-laver-table-have-first-row-period-32
(the question, in the formulation of the community proposal https://lefttosolve.com/p/laver-table-period-32)

For each integer `n ≥ 0` put `N = 2 ^ n`. The classical Laver table `A_n` is the unique binary
operation `⋆_n` on `ℤ/Nℤ` satisfying `a ⋆_n 1 = a + 1` and
`a ⋆_n (b ⋆_n c) = (a ⋆_n b) ⋆_n (a ⋆_n c)` for all `a, b, c`; here `0` represents the entry
usually labelled `N`. Let `p_n` be the least positive integer `p` such that
`1 ⋆_n (j + p) = 1 ⋆_n j` for every integer `j ≥ 0`, with column indices reduced modulo `N`.
Does there exist `n ≥ 0` with `p_n = 32`?

On MathOverflow `p_n` is the first-row period of the classical Laver table on `2 ^ n` elements;
by a result of Laver, in ZFC + I3 every power of `2` occurs as some `p_n`. One has
`p_9 = 16`, and each successive period stays the same or doubles, so the question there asks for
a direct argument in ZFC, using the finite tables themselves, that rules out `p_n = 16` for every
`n ≥ 9`, that is, that shows `p_n = 32` for some `n`.

Conventions:
- Polarity: `main` states the positive answer, that `p_n = 32` for some `n` (the answer that
  Laver's result gives in ZFC + I3); a disproof would show that no `p_n` equals `32`.
- `n : ℕ`, so `n ≥ 0` as in the source. The carrier of `A_n` is `ZMod (2 ^ n)`; `label` sends its
  element `0` to the label `N` and any other `x` to `x.val`, so the labels are `1, …, N`.
- The table is computed by the recursion the two laws force: row `N` is the identity
  (`N ⋆ b = b`), and for `a < N`, `a ⋆ 1 = a + 1` and `a ⋆ (b + 1) = (a ⋆ b) ⋆ (a + 1)`
  (left distributivity applied to `b + 1 = b ⋆ 1`). Every entry of a row `a < N` exceeds `a`, so
  the rows are filled from `N` downward (`tab`). Hence any operation satisfying the two laws is
  this table; the source takes `A_n` to exist (Laver), so `laver n` is `A_n`.
- `firstRowPeriod n` is the `sInf` of the set of positive `p` with `1 ⋆_n (j + p) = 1 ⋆_n j` for
  all `j : ℕ`, the column indices `j + p` and `j` cast to `ZMod (2 ^ n)`. The set contains `N`,
  so this is its least element, `p_n`.

Not stated here: the conditions on the argument itself (MathOverflow asks for a direct
finite-table argument in ZFC; the proposal accepts any Lean proof from the standard foundations,
with no large cardinal hypothesis such as I3), and the further results quoted on the page.

Credit: @cenyejinxi
-/

namespace OMA.S_laver_table_period_32

/-- `tab N k a b` is the entry `a ⋆ b` of the Laver table on the labels `1, …, N`, for the rows
`N - k ≤ a ≤ N` and the columns `1 ≤ b ≤ N`. `tab N 0` holds row `N`, the identity.
`tab N (k + 1)` adds the row `a = N - (k + 1)`: `a ⋆ 1 = a + 1` and
`a ⋆ (b + 1) = (a ⋆ b) ⋆ (a + 1)`, that is, `a ⋆ b` is `c ↦ c ⋆ (a + 1)` iterated `b - 1` times
from `a + 1`, read in the rows above `a`. -/
def tab (N : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k + 1, a, b =>
    if a + (k + 1) = N then (fun c => tab N k c (a + 1))^[b - 1] (a + 1) else tab N k a b

/-- The label in `1, …, 2 ^ n` of an element of `ZMod (2 ^ n)`: `0` has the label `2 ^ n`. -/
def label (n : ℕ) (x : ZMod (2 ^ n)) : ℕ := if x = 0 then 2 ^ n else x.val

/-- The classical Laver table `A_n`, the operation `⋆_n` on `ZMod (2 ^ n)`:
`tab (2 ^ n) (2 ^ n - 1)` holds all the rows `1, …, 2 ^ n`. -/
def laver (n : ℕ) (a b : ZMod (2 ^ n)) : ZMod (2 ^ n) :=
  ((tab (2 ^ n) (2 ^ n - 1) (label n a) (label n b) : ℕ) : ZMod (2 ^ n))

/-- `p_n`: the least positive integer `p` with `1 ⋆_n (j + p) = 1 ⋆_n j` for every integer
`j ≥ 0`, the column indices reduced modulo `2 ^ n`. -/
noncomputable def firstRowPeriod (n : ℕ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ ∀ j : ℕ,
    laver n 1 ((j + p : ℕ) : ZMod (2 ^ n)) = laver n 1 (j : ZMod (2 ^ n))}

/-- The positive answer: some classical Laver table has first-row period `32`. -/
theorem main : ∃ n : ℕ, firstRowPeriod n = 32 := by
  sorry

end OMA.S_laver_table_period_32
