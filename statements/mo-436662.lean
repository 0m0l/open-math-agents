import Mathlib

/-!
# Gottfried Helms' tetra-eta series

Source: https://mathoverflow.net/questions/436662 (question body).
Credit: @yhay81

The question considers the divergent series `T₂(x) = - ∑_{n ≥ 1} (-1)^n n^(n^x)`. Its body
states that the terms do not tend to zero, so the series converges nowhere, but that for
`Re x < 0` weak summation methods, for instance Abel summation, can be applied to it and give
a value. This file states that claim for real `x < 0`:

* the terms `n^(n^x)` tend to `1` (so they do not tend to zero);
* for `0 ≤ r < 1` the series `- ∑_{n ≥ 1} (-1)^n n^(n^x) r^n` converges;
* its sum has a (finite) limit as `r → 1` from below, i.e. `T₂(x)` is Abel summable.

Conventions: `n^(n^x)` is `Real.rpow` on both levels, with `n` cast to `ℝ`; the series
starts at `n = 1`, written below with the index `n + 1`. The limit is taken in
`𝓝[<] 1` (`r` tends to `1` through reals less than `1`).

Not stated here: complex `x` with `Re x < 0`, Cesàro summation, the value of the sum,
the zero set near `Re x = 0`, and the main question (the behaviour of `T₂` for `Re x ≥ 0`).
-/

open Filter Topology

namespace OMA.S_mo_436662

/-- The `n`-th term `n^(n^x)` of the series (real powers). -/
noncomputable def term (x : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ ((n : ℝ) ^ x)

/-- The Abel partial function `- ∑_{n ≥ 1} (-1)^n n^(n^x) r^n`. -/
noncomputable def abelSum (x r : ℝ) : ℝ :=
  - ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * term x (n + 1) * r ^ (n + 1)

/-- For real `x < 0`: the terms tend to `1`, the Abel series converges for `0 ≤ r < 1`, and its
sum has a limit as `r → 1⁻`. -/
theorem main :
    ∀ x : ℝ, x < 0 →
      Tendsto (term x) atTop (𝓝 1) ∧
        (∀ r : ℝ, 0 ≤ r → r < 1 →
          Summable fun n : ℕ => (-1 : ℝ) ^ (n + 1) * term x (n + 1) * r ^ (n + 1)) ∧
        ∃ L : ℝ, Tendsto (abelSum x) (𝓝[<] 1) (𝓝 L) := by
  sorry

end OMA.S_mo_436662
