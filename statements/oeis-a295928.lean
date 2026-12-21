import Mathlib

/-!
# A295928: counting the fill matrices of triangular bootstrap percolation

Source: https://oeis.org/A295928
Credit: @synrize

A295928 (Gerhard Kirchner, 2017) counts triangular matrices `T(n,i,k)`, `k <= i <= n`, with entries
`0` or `1` such that each triple `{T(n,i,k), T(n,i,k+1), T(n,i-1,k)}` containing a single `0` can be
successively replaced by `{1, 1, 1}` until finally no `0` entry remains.  Its data line starts

  1, 1, 3, 16, 122, 1188, 13844, 185448, 2781348, ...

(the offset is 0, so the first term counts the empty matrix).

Reading of the source (conventions made explicit):
* The board of index `n` is the set of cells `(i, k)` with `1 <= k <= i <= n`;
* a primitive triangle is the triple `{(i,k), (i,k+1), (i-1,k)}` for `1 <= k < i <= n`, as stated in
  the comment of the entry (there are `n*(n-1)/2` of them);
* one replacement step takes a primitive triangle containing exactly one `0` and replaces the three
  cells of the triangle by `1`, i.e. it flips that single `0` to `1`;
* as the comment of the entry states, the matrices counted have `n*(n-1)/2` zeros and `n` ones, i.e.
  exactly `n` one-cells; this is the count formalised here, and it reproduces the data line;
* the process is monotone: a `0` that can be flipped stays flippable until it is flipped, and
  flipping it cannot make another `0` unflippable.  Hence the set of fillable matrices does not
  depend on the order of the replacements, and it can be decided by the deterministic greedy
  procedure below (flip the first available triangle, `board.card` times).
* The entry records the asymptotic formula (Juliette Schabanel, 2025)
  `a(n) ~ c * n! * exp(sqrt(12*n)) * n^(5/12)`, where `c` is a positive constant which is not
  specified; this is formalised as the existence of such a positive `c`.

Data check: with the definitions below, the greedy procedure gives `1, 1, 3, 16, 122, 1188, 13844`
for `n = 0, 1, ..., 6`, matching the first seven terms of the data line of the entry.
-/

namespace OMA.S_oeis_a295928

/-- The cells of the triangular matrix of index `n`: the pairs `(i, k)` with `1 <= k <= i <= n`. -/
def board (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n).biUnion (fun i => (Finset.Icc 1 (i + 1)).image (fun k => (i + 1, k)))

/-- The primitive triangles of A295928: for `1 <= k < i <= n` the triple of cells
`{(i,k), (i,k+1), (i-1,k)}`. -/
def triangles (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((Finset.Icc 2 n).biUnion (fun i => (Finset.Icc 1 (i - 1)).image (fun k => (i, k)))).image
    (fun p => insert (p.1, p.2) (insert (p.1, p.2 + 1) ({(p.1 - 1, p.2)} : Finset (ℕ × ℕ))))

/-- One greedy replacement step: if some primitive triangle has exactly one zero cell (exactly two
of its cells in `S`), replace that triangle by ones; otherwise do nothing. -/
noncomputable def greedy (n : ℕ) (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  match (triangles n).toList.find? (fun T => decide ((S ∩ T).card = 2)) with
  | some T => S ∪ T
  | none => S

/-- The result of `k` greedy replacement steps starting from `S`.  Since the replacement process is
monotone, `k = card of the board` steps suffice to reach the final state whenever it is reachable. -/
noncomputable def closure (n : ℕ) : ℕ → Finset (ℕ × ℕ) → Finset (ℕ × ℕ)
  | 0, S => S
  | k + 1, S => closure n k (greedy n S)

/-- A295928(n): the number of triangular matrices with exactly `n` one-cells from which the
replacement process can clear all zeros, i.e. reaches the all ones matrix. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((board n).powerset.filter (fun S => S.card = n ∧ closure n (board n).card S = board n)).card

/-- The asymptotic formula recorded in A295928: `a(n) ~ c * n! * exp(sqrt(12n)) * n^(5/12)`, for a
positive constant `c`. -/
theorem main :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ =>
          (a n : ℝ) /
            ((n.factorial : ℝ) * Real.exp (Real.sqrt (12 * (n : ℝ))) *
              Real.rpow (n : ℝ) ((5 : ℝ) / 12)))
        Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a295928
