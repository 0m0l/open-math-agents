import Mathlib

/-!
# Is there a Shellsort that beats Pratt's 1971 step sizes?

Source: https://math.mit.edu/~poonen/papers/shell.pdf
Credit: @nlhoahiep

Question, as the problem states it: "Shellsort is run with a strictly decreasing list of step sizes,
ending with 1, that may depend on n. Pratt's steps 2^a 3^b in decreasing order give a worst case of
order n (log n)² comparisons; every choice needs at least order n (log n / log log n)². Is there a
decreasing choice whose worst case is smaller than every constant times n (log n)²?"

Conventions:
* Shellsort with steps `h₁ > h₂ > ⋯ > h_t = 1` performs, for each step `h` in turn, an insertion
  sort of every `h`-chain (Knuth's formulation): for `i = h, …, n − 1`, the entry at position `j = i`
  is compared with the entry at `j − h` and swapped while `j ≥ h` and the entry at `j − h` is
  larger; every comparison of two entries counts once. `sift` performs one such insertion (with
  enough fuel, `j + 1`, since `j` decreases by `h ≥ 1` at each swap) and returns the array and the
  number of comparisons.
* Arrays of length `n` are functions `ℕ → ℕ` (positions `0, …, n−1` used). The worst case on `n`
  keys is the maximum of the comparison count over the `n!` orderings of `n` distinct keys
  (`Equiv.Perm (Fin n)`).
* A choice of steps is a list `steps n` for each `n`, strictly decreasing and ending with `1`.
  "Smaller than every constant times n (log n)²" means `o(n (log n)²)`: for each `c > 0`, the worst
  case is below `c n (log n)²` for all large `n`.

`main` states the positive answer. Its negation is the negative answer.
-/

namespace OMA.S_shellsort_worst_case_pratt

open Filter

/-- Insert the entry at position `j` into its `h`-chain, with fuel `m`; returns the new array and
the number of comparisons made. -/
def sift (h : ℕ) : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) × ℕ
  | 0, _, a => (a, 0)
  | m + 1, j, a =>
    if h ≤ j then
      if a j < a (j - h) then
        let b : ℕ → ℕ := fun k => if k = j then a (j - h) else if k = j - h then a j else a k
        let r := sift h m (j - h) b
        (r.1, r.2 + 1)
      else (a, 1)
    else (a, 0)

/-- One `h`-sorting pass over positions `h, …, n − 1`: the final array and the comparison count. -/
def pass (n h : ℕ) (a : ℕ → ℕ) : (ℕ → ℕ) × ℕ :=
  (List.range n).foldl
    (fun acc i => if h ≤ i then
        let r := sift h (i + 1) i acc.1
        (r.1, acc.2 + r.2)
      else acc) (a, 0)

/-- Shellsort with the given steps: the number of comparisons on the array `a` of length `n`. -/
def comparisons (n : ℕ) (steps : List ℕ) (a : ℕ → ℕ) : ℕ :=
  (steps.foldl (fun acc h => let r := pass n h acc.1; (r.1, acc.2 + r.2)) (a, 0)).2

/-- The worst-case number of comparisons on `n` distinct keys. -/
def worstCase (n : ℕ) (steps : List ℕ) : ℕ :=
  Finset.univ.sup fun π : Equiv.Perm (Fin n) =>
    comparisons n steps (fun k => if h : k < n then (π ⟨k, h⟩ : ℕ) else 0)

/-- Some choice of decreasing steps ending with `1` gives worst case `o(n (log n)²)`. -/
theorem main : ∃ steps : ℕ → List ℕ,
    (∀ n, (steps n).Pairwise (· > ·) ∧ (steps n).getLast? = some 1) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      (worstCase n (steps n) : ℝ) < c * n * Real.log n ^ 2 := by
  sorry

end OMA.S_shellsort_worst_case_pratt
