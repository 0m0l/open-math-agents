import FormalConjectures.ErdosProblems.«1052»

/-!
# Low `2`-adic Valuation Classification Reduction for Erdős Problem 1052

Every unitary perfect number `n` has a `2`-adic valuation `a = n.factorization 2`.
In `H1` we isolate the complete unconditional classification of all unitary perfect numbers
with `n.factorization 2 ≤ 2`: across all of `ℕ`, the only solutions are `6`, `60`, and `90`
(simultaneously ruling out all odd unitary perfect numbers `a = 0`, all `2 * m` except `6` and `90`,
and all `4 * m` except `60`). Combining `H1` with `H2` (finiteness for `3 ≤ n.factorization 2`)
yields `{n | Erdos1052.IsUnitaryPerfect n}.Finite`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R50

/-- Complete classification of unitary perfect numbers with `2`-adic valuation at most `2`:
every such integer is `6`, `60`, or `90`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 2 ≤ 2 →
    n = 6 ∨ n = 60 ∨ n = 90

/-- Finiteness of unitary perfect numbers divisible by `8` (`3 ≤ n.factorization 2`). -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 3 ≤ n.factorization 2}.Finite

theorem main : H1 → H2 → type_of% @Erdos1052.erdos_1052 := by
  intro hlow hhigh
  have hfin_low : ({6, 60, 90} : Set ℕ).Finite := by simp
  refine (hfin_low.union hhigh).subset ?_
  intro n hn
  by_cases hle : n.factorization 2 ≤ 2
  · left
    rcases hlow n hn hle with rfl | rfl | rfl <;> simp
  · right
    exact ⟨hn, by omega⟩

end OMA.R_Erdos1052_erdos_1052_R50
