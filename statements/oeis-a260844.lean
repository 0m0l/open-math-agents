import Mathlib

/-!
# OEIS A260844: discriminants of iterated continued fractions starting at 5

Source: https://oeis.org/A260844
Let `f(x) = [x, x, x, ...] = (x + sqrt(x^2 + 4)) / 2`, the positive root of `Y^2 - x Y - 1 = 0`.
A260844(n) (offset 0) is the field discriminant of the number field generated over `ℚ` by the
`n`-th composite `f(f(...f(5)...))` (`n` applications of `f`); the zeroth field is `ℚ`, so
`a(0) = 1`, and `a(1) = 29`, `a(2) = 4205`, `a(3) = 59075645525`.
Conjecture (Clark Kimberling, Sep 16 2015): `a(n+1)` is divisible by `a(n)^2` for `n ≥ 1`.

Conventions. `x n` is the real number `f^[n](5)`, so `x 0 = 5`; `K n = ℚ(x n)` is taken as an
intermediate field of `ℝ / ℚ`, and its field discriminant is Mathlib's `NumberField.discr` (an integer;
divisibility in `ℤ` does not depend on signs).
The `NumberField` instance only needs `x n` to be integral over `ℚ`, which holds by induction since
`x (n + 1)` is a root of `Y^2 - (x n) Y - 1`. The conjecture is stated for `n ≥ 1`, as in the entry
(for `n = 0` it holds trivially since `a(0) = 1`). The definition reproduces `a(1), ..., a(4)`
(checked by computing the minimal polynomials of `x 1, ..., x 4`, of degrees 2, 4, 8, 16, and
their field discriminants). The entry's Mathematica program is not used here.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a260844

/-- `x n = f^[n](5)` with `f(x) = (x + sqrt(x^2 + 4)) / 2`. -/
noncomputable def x : ℕ → ℝ
  | 0 => 5
  | n + 1 => (x n + Real.sqrt (x n ^ 2 + 4)) / 2

/-- The number field `ℚ(x n)` inside `ℝ`. -/
noncomputable def K (n : ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {x n}

instance (n : ℕ) : NumberField (K n) where
  to_charZero := inferInstance
  to_finiteDimensional := IntermediateField.adjoin.finiteDimensional (by
    induction n with
    | zero => simpa [x] using isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 5)
    | succ n ih =>
      have h4 : IsIntegral ℚ (4 : ℝ) := by
        simpa using isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 4)
      have h2 : IsIntegral ℚ (2⁻¹ : ℝ) := by
        simpa using isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 2⁻¹)
      have hy : IsIntegral ℚ (Real.sqrt (x n ^ 2 + 4)) := by
        refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
        rw [Real.sq_sqrt (by positivity)]
        exact (ih.pow 2).add h4
      show IsIntegral ℚ ((x n + Real.sqrt (x n ^ 2 + 4)) / 2)
      rw [div_eq_mul_inv]
      exact (ih.add hy).mul h2)

theorem main : ∀ n : ℕ, 1 ≤ n →
    NumberField.discr (K n) ^ 2 ∣ NumberField.discr (K (n + 1)) := by
  sorry

end OMA.S_oeis_a260844
