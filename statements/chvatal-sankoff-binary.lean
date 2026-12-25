import Mathlib

/-!
# Chvátal–Sankoff constant: tighter certified bounds

Source: V. Chvátal and D. Sankoff, Longest common subsequences of two random sequences, J. Appl.
Probab. 12 (1975); records: `γ > 0.800198854` (Frazier) and `γ ≤ 0.821963` (Tomar), Dec 2026.
Problem: https://lefttosolve.com/cs/p/chvatal-sankoff-binary
Credit: @nlhoahiep

Let `Lₙ` be the length of a longest common subsequence of two independent uniform random bit
strings of length `n`. Then `E[Lₙ]/n` tends to a constant `γ`. Because `E[Lₙ]` is superadditive,
`γ = sup_n E[Lₙ]/n`, so `γ > a` is witnessed by one `n` and `γ ≤ b` is a statement for all `n`.
Certified records: `γ > 0.800198854` and `γ ≤ 0.821963`. Improve either side.

Conventions:
* `lcs s t` is the length of a longest common subsequence (Mathlib's `List.Sublist`), computed by
  the usual recursion. `total n = ∑_{x,y ∈ {0,1}ⁿ} lcs x y = 4ⁿ · E[Lₙ]`.
* Since `γ = sup_{n ≥ 1} total n / (n 4ⁿ)`:
  - a better lower bound is an `n` with `total n / (n 4ⁿ) > 0.800198854`;
  - a better upper bound is a rational `b < 0.821963` with `total n ≤ b · n · 4ⁿ` for every `n`.
* `main` is the disjunction of the two. Either disjunct improves a record; proving the negation
  would show neither can ever be improved.
-/

namespace OMA.S_chvatal_sankoff_binary

/-- Length of a longest common subsequence of two lists. -/
def lcs : List Bool → List Bool → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: s, b :: t => if a = b then lcs s t + 1 else max (lcs (a :: s) t) (lcs s (b :: t))

/-- `∑` of the LCS length over all `4ⁿ` pairs of bit strings of length `n`. -/
def total (n : ℕ) : ℕ :=
  ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, lcs (List.ofFn x) (List.ofFn y)

/-- One of the two certified bounds on the Chvátal–Sankoff constant can be improved. -/
theorem main : (∃ n, 800198854 * n * 4 ^ n < 1000000000 * total n) ∨
    ∃ b : ℚ, b < 821963 / 1000000 ∧ ∀ n, (total n : ℚ) ≤ b * n * 4 ^ n := by
  sorry

end OMA.S_chvatal_sankoff_binary
