import OMAStatements.S_oeis_a275418

/-!
# Reduction of OEIS A275418

The target asserts that three different **exceptional sets are finite**:

1. `{n | 1 < n ∧ c (n-1) = c (n+1) ∧ Odd (c (n-1))}.Finite` — indices where the neighbours agree at an **odd** value.
2. `{n | 1 < n ∧ c (n-1) = 2 ∧ c n = 2 ∧ c (n+1) = 2}.Finite` — indices where three consecutive values are all `2`.
3. `{p | p.Prime ∧ c (p-1) = c (p+1) ∧ (c (p-1)).Prime}.Finite` — **prime** indices where the neighbours agree at a prime
   value.

These are independent finiteness statements about different sets defined by different predicates (odd agreement,
three-way agreement at `2`, prime-indexed prime agreement). A finiteness proof for one set gives no information about
another, and each likely needs its own exceptional-case analysis. Splitting gives three separately attackable finiteness
results; `main` regroups them.
-/

namespace OMA.R_oeis_a275418_R1

open OMA.S_oeis_a275418

/-- Odd agreements between neighbours are finite. -/
def H1 : Prop := {n : ℕ | 1 < n ∧ c (n - 1) = c (n + 1) ∧ Odd (c (n - 1))}.Finite

/-- Three consecutive `2`s are finite. -/
def H2 : Prop := {n : ℕ | 1 < n ∧ c (n - 1) = 2 ∧ c n = 2 ∧ c (n + 1) = 2}.Finite

/-- Prime-indexed prime agreements are finite. -/
def H3 : Prop := {p : ℕ | p.Prime ∧ c (p - 1) = c (p + 1) ∧ (c (p - 1)).Prime}.Finite

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275418.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a275418_R1
