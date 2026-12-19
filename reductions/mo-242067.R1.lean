import OMAStatements.S_mo_242067

/-!
# Reduction of `mo-242067`

The target characterises the **uniqueness of the RSK correspondence** in three independent statements:

1. `∀ n, ∀ f, SatisfiesConditions n rightYamanouchi f → ∀ w ∈ words n, (f w).2 = (rsk w).2` — under the
   right-Yamanouchi conditions, the **second component** is forced to agree with `rsk` (a partial determinacy result,
   valid for **all** `n`).
2. `(∀ n, (∀ f, Satisfying rightYamanouchi → ∀ w ∈ words n, f w = rsk w) ↔ n ≤ 2)` — **full** agreement is equivalent to
   `n ≤ 2`: the correspondence is determined uniquely only up to size `2`.
3. `(∀ n, (∀ f, Satisfying leftYamanouchi → ∀ w ∈ words n, (f w).2 = (rsk w).2) ↔ n ≤ 1)` — the left-Yamanouchi analogue
   for the second component is equivalent to `n ≤ 1`.

These are independent: (1) is an all-`n` determinacy of one component, while (2) and (3) are **iff characterisations with
different thresholds** (`n ≤ 2` versus `n ≤ 1`) for different hypotheses (right vs left Yamanouchi) and different
conclusions (full `f w = rsk w` versus second component only). No one implies another — in particular (1) and (3) concern
different Yamanouchi sides, and (2) is strictly about full agreement. Splitting gives three separately attackable claims;
`main` regroups them.
-/

namespace OMA.R_mo_242067_R1

open OMA.S_mo_242067

/-- Second component agrees with `rsk` for all `n` (right Yamanouchi). -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : Correspondence), SatisfiesConditions n rightYamanouchi f →
    ∀ w ∈ words n, (f w).2 = (rsk w).2

/-- Full uniqueness is equivalent to `n ≤ 2` (right Yamanouchi). -/
def H2 : Prop :=
  ∀ n : ℕ, (∀ f : Correspondence, SatisfiesConditions n rightYamanouchi f →
    ∀ w ∈ words n, f w = rsk w) ↔ n ≤ 2

/-- Second-component uniqueness is equivalent to `n ≤ 1` (left Yamanouchi). -/
def H3 : Prop :=
  ∀ n : ℕ, (∀ f : Correspondence, SatisfiesConditions n leftYamanouchi f →
    ∀ w ∈ words n, (f w).2 = (rsk w).2) ↔ n ≤ 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_242067.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_mo_242067_R1
