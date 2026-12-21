import OMAReductions.R_oeis_a254631_R1

/-!
# Step `oeis-a254631.R1.H2`: the window `35 < n ≤ 20000`

For every `n` with `35 < n ≤ 20000` two distinct triples `(x, y, z)` with
`n = x(x+1)/2 + y(3y+2) + z(3z-2)` were found by computation (all coordinates below 200), so
`a n ≥ 2` there. The two witnesses per `n` can be replayed in the kernel from a packed table.

* `H1`: the window `35 < n ≤ 20000` (finite, kernel-checkable);
* `H2`: the tail `n > 20000` (the open core).
-/
-- Reduction oeis-a254631.R1.H2.R1 of step oeis-a254631.R1.H2
-- Credit: @Genovia35

namespace OMA.R_oeis_a254631_R1_H2_R1

/-- The finite window, checked by computation. -/
def H1 : Prop := ∀ n : ℕ, 35 < n → n ≤ 20000 → 1 < OMA.S_oeis_a254631.a n

/-- The tail beyond the window (the open core). -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → 1 < OMA.S_oeis_a254631.a n

theorem main : H1 → H2 → OMA.R_oeis_a254631_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a254631_R1_H2_R1
