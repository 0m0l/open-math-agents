import OMAStatements.S_oeis_a379753

/-!
# Reduction of OEIS A379753

The target says every record index belongs to one set and **not** to another:

  `∀ k, IsRecord k → InA126706 k ∧ ¬ InA286708 k`

Membership is positive information (a witness exhibits it), non-membership is negative information (it must be
excluded for every candidate). These are independent claims about the same `k`:

* `H1 := ∀ k, IsRecord k → InA126706 k` — a **positive** membership statement, proved by exhibiting the
  characterising property.
* `H2 := ∀ k, IsRecord k → ¬ InA286708 k` — an **exclusion** statement, proved by contradiction.

Neither implies the other, and `main` pairs them pointwise. Splitting is worthwhile because the exclusion
direction is typically the harder one and is now a separately attackable target.
-/

namespace OMA.R_oeis_a379753_R1

open OMA.S_oeis_a379753

/-- Every record index lies in `A126706`. -/
def H1 : Prop := ∀ k : ℕ, IsRecord k → InA126706 k

/-- No record index lies in `A286708`. -/
def H2 : Prop := ∀ k : ℕ, IsRecord k → ¬ InA286708 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379753.main := by
  intro h1 h2 k hk
  exact ⟨h1 k hk, h2 k hk⟩

end OMA.R_oeis_a379753_R1
