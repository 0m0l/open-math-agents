import Mathlib

/-!
# MathOverflow 172804: Prime Hadamard matrices

Source: https://mathoverflow.net/questions/172804
Credit: @YevhenDiachenko0

The question: for every sufficiently large `n`, is there a Hadamard matrix `H` of order `4n`
(entries `1` and `-1`, `H * Hᵀ = 4n • 1`) whose last row and last column consist of ones and such
that every other row `(h_{k,1} ... h_{k,4n})_2` and every other column `(h_{1,k} ... h_{4n,k})_2`,
read as a number in base 2, is a prime?

Conventions: rows and columns are indexed by `Fin (4 * n)` (the last index is `4 * n - 1`); a row
or column is read with its first entry as the most significant binary digit and its last entry as
the units digit; the entry `1` is the digit one and the entry `-1` is the digit zero (the usual
passage from a `±1` matrix to a `0/1` matrix). `sufficiently large` is `∃ N, ∀ n ≥ N`.
-/

namespace OMA.S_mo_172804

open Matrix

/-- `H` is a Hadamard matrix of order `m`: all entries are `1` or `-1` and `H * Hᵀ = m • 1`. -/
def IsHadamard {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (m : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ)

/-- The natural number with binary digits `d 0, d 1, ..., d (m - 1)` (most significant first),
where the entry `1` stands for the digit one and any other entry (that is, `-1`) for zero. -/
def binVal {m : ℕ} (d : Fin m → ℤ) : ℕ :=
  ∑ j : Fin m, if d j = 1 then 2 ^ (m - 1 - (j : ℕ)) else 0

theorem main : ∃ N : ℕ, ∀ n ≥ N, ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ,
    IsHadamard H ∧
    (∀ k : Fin (4 * n), (k : ℕ) = 4 * n - 1 → ∀ j, H k j = 1 ∧ H j k = 1) ∧
    (∀ k : Fin (4 * n), (k : ℕ) ≠ 4 * n - 1 →
      (binVal (fun j => H k j)).Prime ∧ (binVal (fun j => H j k)).Prime) := by
  sorry

end OMA.S_mo_172804
