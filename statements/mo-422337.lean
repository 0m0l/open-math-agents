import Mathlib

/-!
# Do you recognize these numbers related to the higher Airy equations?

Source: https://mathoverflow.net/questions/422337
Credit: @bufoproover

Under a coordinate transformation of the higher Airy equation
`(-d/dy)^(n-1) ψ - y ψ = 0`, the lower-order coefficients have the
form `c_n^(k) = C_n^(k) / n^k` with integer numerators. Find a description
of these numerators that is easier to use, such as a formula, a recurrence,
or an identification with a known sequence. The first three rows, before
zero padding, are `(3, 1)`, `(6, 5, 10)`, and `(10, 15, 75, 231)`.

To fix the transformation left implicit in the source, use the one that
reproduces its table: for integer `n ≥ 3`, put `m = n - 1` and, on `y > 0`,
set `x = y^(n/m)` and `ψ(y) = y^(1/m) u(x)`. Write the transformed equation
with leading term `(-d/dx)^m u` and with the term
`c_n^(k) x^(-k) (-d/dx)^(m-k) u` subtracted for each `1 ≤ k ≤ m`.
The derivative of order zero is the function itself. The table is padded
with zeros for `k > m`; column zero is not used.

The recurrence to be verified starts with `A_n(0,0) = 1` and
`A_n(0,j) = 0` for `j > 0`. For nonnegative `i` and `j`, set
`A_n(i+1,j) = A_n(i,j-1) + (1 + n*j - (n-1)*i) A_n(i,j)`, where
the first summand is zero at `j = 0`. Its proposed numerator in column
`k` is `(-1)^(k-1) A_n(m,m-k)`. The identity below verifies that these
are the coefficients of the transformed operator for every `u` with
derivatives through order `m` on the positive real axis.
-/

namespace OMA.S_mo_422337

open scoped BigOperators

def airyRecurrence (n : ℕ) : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | i + 1, j =>
      (if j = 0 then 0 else airyRecurrence n i (j - 1)) +
        (1 + (n : ℤ) * (j : ℤ) - ((n : ℤ) - 1) * (i : ℤ)) *
          airyRecurrence n i j

def airyNumerator (n k : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ n - 1 then
    (-1 : ℤ) ^ (k - 1) * airyRecurrence n (n - 1) (n - 1 - k)
  else 0

noncomputable def negIteratedDeriv (j : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ j * iteratedDeriv j f t

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∀ u : ℝ → ℝ,
        (∀ j : ℕ, j < n - 1 →
          DifferentiableOn ℝ (iteratedDeriv j u) (Set.Ioi (0 : ℝ))) →
        ∀ y : ℝ, 0 < y →
          let m := n - 1
          let a : ℝ := (n : ℝ) / (m : ℝ)
          let b : ℝ := 1 / (m : ℝ)
          let x := Real.rpow y a
          let ψ : ℝ → ℝ := fun t => Real.rpow t b * u (Real.rpow t a)
          negIteratedDeriv m ψ y - y * ψ y =
            y * Real.rpow y b * a ^ m *
              (negIteratedDeriv m u x -
                (∑ k ∈ Finset.Icc 1 m,
                  ((airyNumerator n k : ℝ) / (n : ℝ) ^ k) *
                    (negIteratedDeriv (m - k) u x / x ^ k)) -
                ((m : ℝ) / (n : ℝ)) ^ m * u x) := by
  sorry

end OMA.S_mo_422337
