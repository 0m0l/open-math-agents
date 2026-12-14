import OMAStatements.S_mo_282017

/-!
# Reduction of `mo-282017`

The target gives four independent **inequalities** for the recurrence `R`:

1. `∀ r s ≥ 2, R (r-1) s + R r (s-1) < R r s + R (r-1) (s-1)` — a **strict** inequality of the two-step sum against the
   full-plus-diagonal sum (a submodularity-type relation).
2. `∀ r s ≥ 2, R (r-1) s + R r (s-1) ≤ 2*(R r s - R (r-1) (s-1))` — a **quantitative bound** relating the same quantities.
3. `∀ r s, s < r → 3 < s → (R r (s-1) < R r s - R (r-1) (s-1) ∧ R r s - R (r-1) (s-1) < R (r-1) s)` — a **two-sided
   squeeze** on the difference, for indices above the diagonal with `s > 3`.
4. `∀ r > 4, R r r ≤ R (r-1) (r-1) + R (r-1) r` — a bound **on the diagonal**.

These are independent: (1) and (2) constrain the same sum in different ways (strict vs quantitative), (3) is a squeeze valid
only above the diagonal, and (4) is a diagonal-only estimate. No one implies another — in particular (1) does not give (2)
(they bound different expressions) and (4) is about a different index region. Splitting gives four separately attackable
inequalities; `main` regroups them.
-/

namespace OMA.R_mo_282017_R1

open OMA.S_mo_282017

/-- Strict two-step inequality. -/
def H1 : Prop :=
  ∀ r s : ℕ, 2 ≤ r → 2 ≤ s →
    R (r - 1) s + R r (s - 1) < R r s + R (r - 1) (s - 1)

/-- Quantitative bound on the same quantities. -/
def H2 : Prop :=
  ∀ r s : ℕ, 2 ≤ r → 2 ≤ s →
    R (r - 1) s + R r (s - 1) ≤ 2 * (R r s - R (r - 1) (s - 1))

/-- Two-sided squeeze above the diagonal. -/
def H3 : Prop :=
  ∀ r s : ℕ, s < r → 3 < s →
    R r (s - 1) < R r s - R (r - 1) (s - 1) ∧ R r s - R (r - 1) (s - 1) < R (r - 1) s

/-- Diagonal bound. -/
def H4 : Prop := ∀ r : ℕ, 4 < r → R r r ≤ R (r - 1) (r - 1) + R (r - 1) r

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_282017.main := by
  intro h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

end OMA.R_mo_282017_R1
