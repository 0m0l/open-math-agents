import OMAStatements.S_oeis_a129817

/-!
# Reduction of OEIS A129817

The target shows that the two sequences `r` and `s` **bracket `e` and both converge to it**, stated as four independent
conjuncts:

1. `∀ n ≥ 3, r n < Real.exp 1 ∧ Real.exp 1 < s n` — `r` is a **lower** bound sequence and `s` an upper one: they trap `e`
   strictly between them.
2. `∀ n ≥ 3, r n < r (n+1) ∧ s (n+1) < s n` — `r` is **increasing** and `s` is **decreasing**: monotone convergence.
3. `Tendsto r atTop (nhds (Real.exp 1))` — `r` **converges to `e`**.
4. `Tendsto s atTop (nhds (Real.exp 1))` — `s` **converges to `e`**.

These are logically independent: the bracketing (1) does not imply convergence; monotonicity (2) does not give the limit
value; and the two convergence statements concern different sequences, so neither implies the other. Together they are the
classical squeeze argument that both sequences converge to `e`, but each piece is a separate obligation — and (1)+(2)
together with either limit already suffices for the other by comparison. Splitting them lets each estimate be proved
alone; `main` regroups them.
-/

namespace OMA.R_oeis_a129817_R1

open Filter

open OMA.S_oeis_a129817

/-- `r` is below `e` and `s` is above `e`. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → r n < Real.exp 1 ∧ Real.exp 1 < s n

/-- `r` is increasing and `s` is decreasing. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → r n < r (n + 1) ∧ s (n + 1) < s n

/-- `r` converges to `e`. -/
def H3 : Prop := Filter.Tendsto r Filter.atTop (nhds (Real.exp 1))

/-- `s` converges to `e`. -/
def H4 : Prop := Filter.Tendsto s Filter.atTop (nhds (Real.exp 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a129817.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_oeis_a129817_R1
