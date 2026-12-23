import Mathlib

namespace OMA.S_oeis_a245219

open Classical

/-- The sequence `s` from OEIS A245219 (0-indexed, so `seq n` corresponds to `f(n + 1, 1)`),
defined by `seq 0 = 1` and `seq (n + 1) = seq n + 1` if `n + 1` belongs to A001951
(i.e. `Nat.floor (k * √2)` for some `k ≥ 1`), else `(seq n)⁻¹`. -/
noncomputable def seq : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    if ∃ k : ℕ, 1 ≤ k ∧ Nat.floor ((k : ℝ) * Real.sqrt 2) = n + 1 then
      seq n + 1
    else
      (seq n)⁻¹

/-- Finite simple continued fraction prefix `[b k; b (k + 1), ..., b (k + n)]`. -/
noncomputable def cfPrefix (b : ℕ → ℕ) : ℕ → ℕ → ℝ
  | k, 0 => (b k : ℝ)
  | k, n + 1 => (b k : ℝ) + (cfPrefix b (k + 1) n)⁻¹

/-- The sequence A097509: `3` at indices of the form `⌊k * (√2 + 1)⌋`, and `2` elsewhere. -/
noncomputable def a097509 (n : ℕ) : ℕ :=
  if ∃ k : ℕ, Nat.floor ((k : ℝ) * (Real.sqrt 2 + 1)) = n then 3 else 2

/-- The supremum `c` of `seq` exists, and its infinite simple continued fraction expansion
is `a097509`. -/
theorem main :
    ∃ c : ℝ, IsLUB (Set.range seq) c ∧
      Filter.Tendsto (fun n => cfPrefix a097509 0 n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a245219