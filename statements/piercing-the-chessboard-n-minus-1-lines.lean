import Mathlib

/-!
# Piercing the chessboard: are n - 1 lines always needed?

Source: https://arxiv.org/abs/2111.09702 (Conjecture 5, latest revision v3)

G. Ambrus, I. Bárány, P. Frankl and D. Varga, Piercing the chessboard (SIAM J. Discrete Math.
37 (2023)). For `n ≥ 1` let `Q_n` denote the `n × n` chessboard embedded in `[-1,1]^2`. Its cells
are the closed squares
  `c_ij = [-1 + (i-1)·(2/n), -1 + i·(2/n)] × [-1 + (j-1)·(2/n), -1 + j·(2/n)]`
with `i, j ∈ [n]`, where `[n] = {1, …, n}`. A line `ℓ ⊂ ℝ²` pierces `c_ij` if
`ℓ ∩ int c_ij ≠ ∅`. Let `p_n` be the minimal number of lines needed to pierce each cell of `Q_n`.

Conjecture 5: for all `n ≥ 3`, `p_n = n - 1`.

(The paper proves `p_2 = 2` and `p_n ≤ n - 1` for every `n ≥ 3`, so the open part is that no
`n - 2` lines pierce every cell of `Q_n`.)

Conventions:
- The plane `ℝ²` is `ℝ × ℝ` with its usual (product) topology, and `int` is Mathlib's
  `interior`, so the interior of the closed square `c_ij` is the open square.
- A line is an `ℓ : AffineSubspace ℝ (ℝ × ℝ)` whose direction is one-dimensional
  (`Module.finrank ℝ ℓ.direction = 1`, as `IsLine` in formal-conjectures). These are exactly the
  sets `{a + t • v | t : ℝ}` with `v ≠ 0`: all lines of the plane, of every slope.
- `ℓ` pierces a cell `c` when `(ℓ ∩ interior c).Nonempty`, the source's `ℓ ∩ int c ≠ ∅`.
- Cells are indexed as in the source, by naturals `1 ≤ i, j ≤ n` (`Finset.Icc 1 n`), `i` along
  the first coordinate and `j` along the second, in the source's coordinates (board `[-1,1]^2`,
  cell side `2/n`). The unit-cell board `[0,n]^2` used on the problem page is the image of this
  one under the affine bijection `x ↦ n(x + 1)/2` in each coordinate, which maps lines onto lines
  and cell interiors onto cell interiors, so it has the same `p_n`.
- A family of lines is a `Finset` of lines and its number of lines is its cardinality; allowing
  repeated lines would not change the minimum.
- `p n` is the `sInf` in `ℕ` of the sizes of the families piercing every cell of `Q_n`. That set
  is nonempty (the `n` vertical lines through the cell centres pierce every cell), so `p n` is
  the minimum the source means.
- `n : ℕ` with the source's hypothesis `3 ≤ n`, so the natural subtraction `n - 1` does not
  truncate and `2/n` divides by a nonzero number.
- The conjecture is stated as the source states it, `p n = n - 1`, so it includes the upper bound
  `p n ≤ n - 1` proved in the paper. A counterexample is an `n ≥ 3` with `p n ≠ n - 1`, that is
  (by the paper) a family of `n - 2` lines piercing every cell of `Q_n`.

Not stated here: the hitting number `h_n` (lines meeting every closed cell) that the source
defines alongside `p_n`, and the paper's other results (`h_n = ⌈n/2⌉`, `p_2 = 2`, and
`p_n > 0.7n` for large `n`).

Credit: @cenyejinxi
-/

namespace OMA.S_piercing_the_chessboard_n_minus_1_lines

/-- The cell `c_ij` of the `n × n` chessboard `Q_n` in `[-1,1]^2`, for `1 ≤ i, j ≤ n`: the closed
square `[-1 + (i-1)·(2/n), -1 + i·(2/n)] × [-1 + (j-1)·(2/n), -1 + j·(2/n)]`. -/
noncomputable def cell (n i j : ℕ) : Set (ℝ × ℝ) :=
  Set.Icc (-1 + ((i : ℝ) - 1) * (2 / (n : ℝ))) (-1 + (i : ℝ) * (2 / (n : ℝ))) ×ˢ
    Set.Icc (-1 + ((j : ℝ) - 1) * (2 / (n : ℝ))) (-1 + (j : ℝ) * (2 / (n : ℝ)))

/-- A line in the plane: an affine subspace of `ℝ × ℝ` whose direction is one-dimensional. -/
def IsLine (ℓ : AffineSubspace ℝ (ℝ × ℝ)) : Prop :=
  Module.finrank ℝ ℓ.direction = 1

/-- `ℓ` pierces `c`: it meets the interior of `c`. -/
def Pierces (ℓ : AffineSubspace ℝ (ℝ × ℝ)) (c : Set (ℝ × ℝ)) : Prop :=
  ((ℓ : Set (ℝ × ℝ)) ∩ interior c).Nonempty

/-- `L` is a family of lines piercing every cell `c_ij`, `1 ≤ i, j ≤ n`, of `Q_n`. -/
def PiercesBoard (n : ℕ) (L : Finset (AffineSubspace ℝ (ℝ × ℝ))) : Prop :=
  (∀ ℓ ∈ L, IsLine ℓ) ∧
    ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, ∃ ℓ ∈ L, Pierces ℓ (cell n i j)

/-- `p_n`: the minimal number of lines needed to pierce each cell of `Q_n`. -/
noncomputable def p (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ L : Finset (AffineSubspace ℝ (ℝ × ℝ)), PiercesBoard n L ∧ L.card = m}

theorem main : ∀ n : ℕ, 3 ≤ n → p n = n - 1 := by
  sorry

end OMA.S_piercing_the_chessboard_n_minus_1_lines
