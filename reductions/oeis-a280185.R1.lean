import OMAStatements.S_oeis_a280185

/-!
# Reduction of OEIS A280185

The target combines **divergence with an attained global minimum**:

1. `Filter.Tendsto a Filter.atTop Filter.atTop` — the sequence **diverges to infinity**.
2. `a 2619 = -92` — the value at index `2619` is exactly `-92`.
3. `∀ n, a 2619 ≤ a n` — that value is a **global lower bound** for the whole sequence.

These are independent: divergence concerns the tail behaviour, (2) is a point evaluation, and (3) is a universal
inequality. In particular (2) and (3) together assert that `-92` is the *attained minimum*, while (1) says the sequence
eventually escapes upward — a sequence can diverge while having any prescribed finite minimum, so neither follows from
the other. Splitting gives a tail statement, a point computation, and a global bound; `main` regroups them.
-/

namespace OMA.R_oeis_a280185_R1

open OMA.S_oeis_a280185

/-- The sequence diverges to infinity. -/
def H1 : Prop := Filter.Tendsto a Filter.atTop Filter.atTop

/-- The value at `2619`. -/
def H2 : Prop := a 2619 = -92

/-- No term is below the value at `2619`. -/
def H3 : Prop := ∀ n : ℕ, a 2619 ≤ a n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a280185.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a280185_R1
