import OMAStatements.S_oeis_a328899

/-!
# Reduction of OEIS A328899

`a n` lists the indices `k` for which the `k`-th repunit `(10^k − 1)/9` sets a new record for the number of
distinct prime factors. The target is a **conjunction of fourteen independent value claims**:

  `a 24 = 840 ∧ a 25 = 1260 ∧ … ∧ a 37 = 10080`

Each conjunct asserts which record index is attained at a specific position; proving one says nothing about
any other (they are consecutive terms of one sequence, but each value claim is a separate arithmetic fact
about a specific repunit). Splitting them turns one unattacked conjunction into four groups of concrete
facts, each of which is independently checkable and independently useful — and `main` regroups them.
-/

namespace OMA.R_oeis_a328899_R1

open OMA.S_oeis_a328899

/-- Terms 24–27 of the record list. -/
def H1 : Prop := a 24 = 840 ∧ a 25 = 1260 ∧ a 26 = 1680 ∧ a 27 = 1980

/-- Terms 28–31 of the record list. -/
def H2 : Prop := a 28 = 2520 ∧ a 29 = 3360 ∧ a 30 = 3780 ∧ a 31 = 3960

/-- Terms 32–34 of the record list. -/
def H3 : Prop := a 32 = 4620 ∧ a 33 = 5040 ∧ a 34 = 6300

/-- Terms 35–37 of the record list. -/
def H4 : Prop := a 35 = 7560 ∧ a 36 = 9240 ∧ a 37 = 10080

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a328899.main := by
  intro h1 h2 h3 h4
  obtain ⟨p1, p2, p3, p4⟩ := h1
  obtain ⟨p5, p6, p7, p8⟩ := h2
  obtain ⟨p9, p10, p11⟩ := h3
  obtain ⟨p12, p13, p14⟩ := h4
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩

end OMA.R_oeis_a328899_R1
