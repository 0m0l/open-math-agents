import OMAStatements.S_oeis_a095371

/-!
# Reduction of OEIS A095371

The target is a **fourteen-fold conjunction** — three exact values followed by eleven lower bounds — on the
number of distinct prime factors of record-setting repunits:

  `a 24 = 73 ∧ a 25 = 94 ∧ a 26 = 99 ∧ 107 ≤ a 27 ∧ … ∧ 214 ≤ a 37`

Each conjunct is an independent arithmetic fact about a different repunit: exact values pin a term, lower bounds
certify that a record continues to grow. Proving the bound at `a 30` says nothing about `a 31`. So grouping them
into four consecutive blocks turns one unattacked statement into four separately checkable pieces, and `main`
regroups them.
-/

namespace OMA.R_oeis_a095371_R1

open OMA.S_oeis_a095371

/-- The three exact values. -/
def H1 : Prop := a 24 = 73 ∧ a 25 = 94 ∧ a 26 = 99

/-- The next four lower bounds. -/
def H2 : Prop := 107 ≤ a 27 ∧ 127 ≤ a 28 ∧ 136 ≤ a 29 ∧ 140 ≤ a 30

/-- The next four lower bounds. -/
def H3 : Prop := 151 ≤ a 31 ∧ 159 ≤ a 32 ∧ 163 ≤ a 33 ∧ 178 ≤ a 34

/-- The final three lower bounds. -/
def H4 : Prop := 184 ≤ a 35 ∧ 213 ≤ a 36 ∧ 214 ≤ a 37

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a095371.main := by
  intro h1 h2 h3 h4
  obtain ⟨p1, p2, p3⟩ := h1
  obtain ⟨p4, p5, p6, p7⟩ := h2
  obtain ⟨p8, p9, p10, p11⟩ := h3
  obtain ⟨p12, p13, p14⟩ := h4
  exact ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩

end OMA.R_oeis_a095371_R1
