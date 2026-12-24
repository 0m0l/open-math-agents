import OMAStatements.S_oeis_a019334

/-!
# Reduction of OEIS A019334

The target gives three **asymptotic-density** statements of the same shape (each a limit equalling `1`):

1. `Q N / (artinConstant · N / log N) → 1` — `Q` grows like `artinConstant · N / log N` (the Artin-type density law).
2. `Qb N 5 / ((3/5) · Q N) → 1` — asymptotically **`3/5`** of the `Q`-count is accounted for by `Qb · 5`.
3. `Qb N 7 / ((2/5) · Q N) → 1` — asymptotically **`2/5`** is accounted for by `Qb · 7`.

These are independent: (1) fixes the growth of `Q` itself, while (2) and (3) are ratio statements *between* `Qb` and `Q` at
different parameters (`5` and `7`). Knowing the overall density says nothing about the split between `5` and `7`, and the
two split statements concern disjoint parameter values. Note also that `3/5 + 2/5 = 1`, so (2) and (3) together partition
the whole — but neither implies the other. Splitting gives three separately attackable limits; `main` regroups them.
-/

namespace OMA.R_oeis_a019334_R1

open Filter Topology

open OMA.S_oeis_a019334

/-- `Q` grows like `artinConstant · N / log N`. -/
def H1 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (Q N : ℝ) / (artinConstant * (N : ℝ) / Real.log (N : ℝ)))
    Filter.atTop (nhds 1)

/-- The `5`-part is asymptotically `3/5` of `Q`. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (Qb N 5 : ℝ) / ((3 / 5 : ℝ) * (Q N : ℝ)))
    Filter.atTop (nhds 1)

/-- The `7`-part is asymptotically `2/5` of `Q`. -/
def H3 : Prop :=
  Filter.Tendsto
    (fun N : ℕ => (Qb N 7 : ℝ) / ((2 / 5 : ℝ) * (Q N : ℝ)))
    Filter.atTop (nhds 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a019334.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a019334_R1
