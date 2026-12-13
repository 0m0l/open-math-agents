import OMAStatements.S_opg_exact_colorings_of_graphs

-- Reduction opg-exact-colorings-of-graphs.R1 of Exact colorings of graphs
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The conjecture is a conjunction over `(c, m)`: `P(c, m)` holds for `m = 1`, `m = 2` and `m = c`,
and fails for `3 ≤ m < c`.

Proved here: `P(c, c)`, since an exact colouring uses all `c` colours on `ℕ` itself. `H1` (`m = 1`,
infinite Ramsey), `H2` (`m = 2`) and `H3` (failure for `3 ≤ m < c`) are the remaining parts, and
`main` assembles the equivalence from them.
-/

namespace OMA.R_opg_exact_colorings_of_graphs_R1

open OMA.S_opg_exact_colorings_of_graphs

/-- `m = 1`: an infinite monochromatic complete subgraph (the infinite Ramsey theorem for pairs). -/
def H1 : Prop := ∀ c : ℕ, 1 ≤ c → P c 1

/-- `m = 2`: an infinite complete subgraph with exactly two colours. -/
def H2 : Prop := ∀ c : ℕ, 2 ≤ c → P c 2

/-- The open direction: `P(c, m)` fails for `3 ≤ m < c` (Stacey and Weidl: for each `m ≥ 3` it fails
for all `c ≥ C(m)`). -/
def H3 : Prop := ∀ c m : ℕ, 3 ≤ m → m < c → ¬ P c m

/-- `P(c, c)`: the whole vertex set already sees all `c` colours. -/
lemma P_self (c : ℕ) : P c c := by
  intro col hcol
  refine ⟨Set.univ, Set.infinite_univ, ?_⟩
  rw [hcol, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_exact_colorings_of_graphs.main := by
  intro h1 h2 h3 c m hm hmc
  constructor
  · intro hP
    by_contra h
    push Not at h
    exact h3 c m (by omega) (by omega) hP
  · rintro (rfl | rfl | rfl)
    · exact h1 c hmc
    · exact h2 c hmc
    · exact P_self c

end OMA.R_opg_exact_colorings_of_graphs_R1
